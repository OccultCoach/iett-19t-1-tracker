import argparse
import html
import json
import math
import os
import re
import sys
import time
import xml.etree.ElementTree as ET
from datetime import datetime, time as dtime, timedelta
from pathlib import Path
from typing import Optional

import requests

# ==================== VARSAYILAN AYARLAR ====================
KNOWN_STOPS = {
    "210231": {
        "name": "ATAŞEHİR İLÇE MİLLİ EĞİTİM MÜDÜRLÜĞÜ",
        "direction": "Ataşehir",
        "lat": 40.9830794,
        "lon": 29.1146092,
        "routes": ["10", "10A", "19T", "KM46"],
        "depart_stops": [
            {"code": "210651", "name": "Akdeniz Caddesi", "approx_offset_min": 2},
            {"code": "286221", "name": "48. Sokak", "approx_offset_min": 4},
            {"code": "211462", "name": "Kılıç Reis", "approx_offset_min": 6},
        ],
        "prev_2_stop_code": "213571",
        "prev_2_stop_name": "Dilek Sabancı Caddesi",
    },
    "213861": {
        "name": "DİLEK SABANCI MESLEKİ VE TEKNİK ANADOLU LİSESİ",
        "direction": "Hal Yönü",
        "lat": 40.985614,
        "lon": 29.118629,
        "routes": ["19T", "10A", "KM46"],
    },
    "213862": {
        "name": "DİLEK SABANCI MESLEKİ VE TEKNİK ANADOLU LİSESİ",
        "direction": "Ataşehir Yönü",
        "lat": 40.985614,
        "lon": 29.118629,
        "routes": ["19T", "10A", "KM46"],
    },
}

DEFAULT_STOP_CODE = "210231"
TARGET_STOP_NAME = KNOWN_STOPS[DEFAULT_STOP_CODE]["name"]
DEFAULT_ROUTES = KNOWN_STOPS[DEFAULT_STOP_CODE]["routes"]

# Tekil yedek koordinatlar (210231 Google Maps pin koordinatı)
TARGET_LAT = KNOWN_STOPS[DEFAULT_STOP_CODE]["lat"]
TARGET_LON = KNOWN_STOPS[DEFAULT_STOP_CODE]["lon"]

POLL_INTERVAL_SEC = 25          # İstek sıklığı (saniye)
MIN_EFFECTIVE_SPEED_KMH = 18.0  # Araç kırmızı ışıkta/durakta (0 km/s) ise taban hız
MAX_EFFECTIVE_SPEED_KMH = 45.0  # Aşırı iyimser ETA tahmini için üst sınır
ROAD_FACTOR = 1.28              # Kuş uçuşu mesafe -> şehir içi yol mesafesi katsayısı
MAX_DISTANCE_KM = 15.0          # Bundan uzak araçları yok say
AT_STOP_RADIUS_KM = 0.12        # 120 m ve altı "GEÇMEKTE" sayılır
TREND_EPSILON_KM = 0.02         # 20 m altındaki farkları gürültü say
REQUEST_TIMEOUT = 20

# İETT SOAP Uç Noktaları
STOP_URL = "https://api.ibb.gov.tr/iett/UlasimAnaVeri/HatDurakGuzergah.asmx"
FLEET_URL = "https://api.ibb.gov.tr/iett/FiloDurum/SeferGerceklesme.asmx"

# iett.istanbul Web Uç Noktaları (ikincil kaynak / fallback)
WEB_STATION_INFO_URL = "https://iett.istanbul/tr/RouteStation/GetStationInfo"
WEB_ROUTES_BY_STATION_URL = "https://iett.istanbul/tr/RouteStationAgent/GetRouteByStation"

WEB_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Accept": "text/html,application/json,*/*",
    "Accept-Language": "tr-TR,tr;q=0.9,en-US;q=0.8,en;q=0.7",
}

DEFAULT_CONFIG_PATH = Path(__file__).with_name("config.json")
ALERT_THRESHOLDS_MIN = (10.0, 5.0, 2.0)
# ============================================================


class IettApiError(RuntimeError):
    """İETT SOAP/Web servisinden dönen anlamlı API hatası."""


def tr_upper(text: str) -> str:
    """Türkçe karakter kurallarına uygun büyük harfe çevirme."""
    return str(text).replace("i", "İ").replace("ı", "I").upper()


def parse_float(value, default: Optional[float] = None) -> Optional[float]:
    if value is None:
        return default
    s = str(value).strip().replace(",", ".")
    if not s:
        return default
    try:
        return float(s)
    except ValueError:
        return default


def normalize_route_code(code: str) -> str:
    """'19T-1' -> '19T' gibi temel hat kodu eşleşmesi için normalize eder."""
    c = str(code or "").strip().upper()
    return c.split("-")[0] if "-" in c else c


def route_matches(vehicle_route: str, target_routes: list[str]) -> bool:
    """Araç hat kodunun hedef hatlardan biriyle (varyant dahil) eşleşip eşleşmediğini kontrol eder."""
    v_raw = str(vehicle_route or "").strip().upper()
    if not v_raw:
        return False
    v_base = normalize_route_code(v_raw)
    for t in target_routes:
        t_raw = t.strip().upper()
        if t_raw == "ALL":
            return True
        if v_raw == t_raw or v_base == normalize_route_code(t_raw):
            return True
    return False


def strip_html(text: str) -> str:
    """HTML etiketlerini temizleyip boşlukları normalize eder."""
    cleaned = re.sub(r"<[^>]+>", " ", text or "")
    return re.sub(r"\s+", " ", html.unescape(cleaned)).strip()


def soap_post_json(url: str, action: str, body_inner_xml: str, timeout: int = REQUEST_TIMEOUT) -> list:
    """İETT SOAP servisine istek atar ve gömülü JSON dizisini Python listesi olarak döner."""
    envelope = f"""<?xml version="1.0" encoding="utf-8"?>
<soap:Envelope xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance"
               xmlns:xsd="http://www.w3.org/2001/XMLSchema"
               xmlns:soap="http://schemas.xmlsoap.org/soap/envelope/">
  <soap:Body>
    {body_inner_xml}
  </soap:Body>
</soap:Envelope>"""

    headers = {
        "Content-Type": "text/xml; charset=utf-8",
        "SOAPAction": f'"http://tempuri.org/{action}"',
        "User-Agent": WEB_HEADERS["User-Agent"],
        "Accept": "text/xml, application/xml, */*",
    }

    resp = requests.post(url, data=envelope.encode("utf-8"), headers=headers, timeout=timeout)

    if resp.status_code != 200:
        if "Policy Falsified" in resp.text:
            raise IettApiError(
                f"{action}: İBB API Gateway 'Policy Falsified' (HTTP {resp.status_code}) döndürdü."
            )
        raise IettApiError(f"{action}: HTTP {resp.status_code} hatası alındı.")

    root = ET.fromstring(resp.text)
    result_tag = f"{{http://tempuri.org/}}{action}Result"
    result_el = root.find(f".//{result_tag}")
    if result_el is None or not result_el.text:
        return []

    data = json.loads(result_el.text)
    return data if isinstance(data, list) else []


def fetch_web_routes_by_station(stop_code: str, timeout: int = REQUEST_TIMEOUT) -> list[tuple[str, str]]:
    """iett.istanbul üzerinden duraktan geçen hat kodlarını ve adlarını çeker."""
    resp = requests.get(
        WEB_ROUTES_BY_STATION_URL,
        params={"dcode": stop_code, "langid": "1", "debug": "0"},
        headers=WEB_HEADERS,
        timeout=timeout,
    )
    resp.raise_for_status()
    payload = resp.json()
    fragment = payload.get("html", "") if isinstance(payload, dict) else ""
    matches = re.findall(r"<span>([^<]+)</span>\s*<p>([^<]+)</p>", fragment)
    return [(code.strip().upper(), html.unescape(name.strip())) for code, name in matches]


def parse_web_station_info_html(fragment: str) -> tuple[Optional[str], list[dict]]:
    """GetStationInfo HTML yanıtından uyarı mesajını veya canlı hat/varış satırlarını ayıklar."""
    unavailable_match = re.search(
        r"class=['\"]live-data-unavailable['\"][^>]*>(.*?)</p>",
        fragment,
        re.IGNORECASE | re.DOTALL,
    )
    unavailable_msg = strip_html(unavailable_match.group(1)) if unavailable_match else None

    arrivals: list[dict] = []
    # Her line-item bloğunu ayıkla (başlık satırını atla)
    for block in re.findall(r'<div[^>]*class=["\'][^"\']*line-item[^"\']*["\'][^>]*>(.*?)</div>\s*</div>', fragment, re.S):
        if "content-header" in block:
            continue
        parts = [strip_html(p) for p in re.findall(r"<(?:span|p|b|strong)[^>]*>(.*?)</(?:span|p|b|strong)>", block, re.S)]
        parts = [p for p in parts if p]
        if len(parts) >= 2:
            arrivals.append({
                "hat_kodu": parts[0].upper(),
                "info": " | ".join(parts[1:]),
            })

    return unavailable_msg, arrivals


def fetch_web_station_info(
    stop_code: str,
    timeout: int = REQUEST_TIMEOUT,
    retries: int = 5,
) -> tuple[Optional[str], list[dict]]:
    """iett.istanbul GetStationInfo uç noktasından anlık durak varış bilgisini çeker."""
    last_result: tuple[Optional[str], list[dict]] = (None, [])
    for attempt in range(max(1, retries)):
        # Sticky-session ile bozuk düğüme takılmamak için her denemede taze istek + cache-buster
        resp = requests.get(
            WEB_STATION_INFO_URL,
            params={"dcode": stop_code, "langid": "1", "_": str(int(time.time() * 1000))},
            headers=WEB_HEADERS,
            timeout=timeout,
        )
        resp.raise_for_status()
        unavailable_msg, arrivals = parse_web_station_info_html(resp.text)
        last_result = (unavailable_msg, arrivals)
        if arrivals or not unavailable_msg:
            return last_result
        if attempt + 1 < retries:
            time.sleep(1.0)
    return last_result


def haversine_km(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    """İki GPS koordinatı arasındaki kuş uçuşu mesafeyi km cinsinden hesaplar."""
    r = 6371.0
    phi1, phi2 = math.radians(lat1), math.radians(lat2)
    dphi = math.radians(lat2 - lat1)
    dlambda = math.radians(lon2 - lon1)

    a = (
        math.sin(dphi / 2) ** 2
        + math.cos(phi1) * math.cos(phi2) * math.sin(dlambda / 2) ** 2
    )
    return 2 * r * math.atan2(math.sqrt(a), math.sqrt(1 - a))


def estimate_eta_minutes(distance_km: float, raw_speed_kmh: float) -> float:
    """Mesafe ve hızdan tahmini varış süresini (dakika) hesaplar."""
    if distance_km <= AT_STOP_RADIUS_KM:
        return 0.0
    road_km = distance_km * ROAD_FACTOR
    effective_speed = raw_speed_kmh if raw_speed_kmh >= 12.0 else MIN_EFFECTIVE_SPEED_KMH
    effective_speed = min(effective_speed, MAX_EFFECTIVE_SPEED_KMH)
    return (road_km / effective_speed) * 60.0


def resolve_stop(stop_code: str, stop_name: str, skip_api: bool = False) -> tuple[float, float, str]:
    """Durak koordinatını önce İETT servisinden (durak kodu ile), olmazsa bilinen kayıttan çözer."""
    known = KNOWN_STOPS.get(stop_code)
    fallback_lat = known["lat"] if known else TARGET_LAT
    fallback_lon = known["lon"] if known else TARGET_LON
    fallback_label = (
        f"{known['name']} - {known['direction']} (Kod: {stop_code})"
        if known
        else f"{stop_name} (Kod: {stop_code or '?'})"
    )

    if skip_api:
        return fallback_lat, fallback_lon, fallback_label

    if stop_code:
        body = f'<GetDurak_json xmlns="http://tempuri.org/"><DurakKodu>{stop_code}</DurakKodu></GetDurak_json>'
        try:
            stops = soap_post_json(STOP_URL, "GetDurak_json", body)
            if stops:
                s = stops[0]
                lat = parse_float(s.get("YKOORDINATI"))
                lon = parse_float(s.get("XKOORDINATI"))
                if lat is not None and lon is not None:
                    return lat, lon, f"{s.get('SDURAKADI', stop_name)} (Kod: {s.get('SDURAKKODU', stop_code)})"
        except Exception as e:
            print(f"[Uyarı] SOAP durak sorgusu başarısız ({e}). Bilinen koordinat kullanılıyor.")

    return fallback_lat, fallback_lon, fallback_label


def extract_vehicle_fields(v: dict) -> Optional[dict]:
    """İETT araç JSON nesnesinden alan adlarını esnek şekilde ayıklar."""
    lowered = {str(k).lower(): val for k, val in v.items()}
    kapi_no = str(lowered.get("kapino") or lowered.get("kapinumarasi") or "?").strip()
    hat_kodu = str(lowered.get("hatkodu") or lowered.get("hat") or "?").strip()
    lat = parse_float(lowered.get("enlem") if "enlem" in lowered else lowered.get("lat"))
    lon = parse_float(lowered.get("boylam") if "boylam" in lowered else lowered.get("lon"))
    if lat is None or lon is None:
        return None
    speed = parse_float(lowered.get("hiz"), 0.0) or 0.0
    ts = str(lowered.get("saat") or "-").strip()
    return {
        "kapi_no": kapi_no,
        "hat_kodu": hat_kodu,
        "lat": lat,
        "lon": lon,
        "speed": speed,
        "ts": ts,
    }


def get_route_vehicles_soap(target_routes: list[str]) -> list[dict]:
    """Hedef hatlara ait canlı otobüs konumlarını İETT SOAP servisinden çeker."""
    collected: list[dict] = []
    seen_keys: set[tuple[str, str, str]] = set()
    last_error: Optional[Exception] = None

    for route in target_routes:
        if route.upper() == "ALL":
            continue
        try:
            body = f'<GetHatOtoKonum_json xmlns="http://tempuri.org/"><HatKodu>{route}</HatKodu></GetHatOtoKonum_json>'
            data = soap_post_json(FLEET_URL, "GetHatOtoKonum_json", body)
            for item in data:
                parsed = extract_vehicle_fields(item)
                if not parsed:
                    continue
                key = (parsed["kapi_no"], parsed["hat_kodu"], parsed["ts"])
                if key not in seen_keys:
                    seen_keys.add(key)
                    collected.append(parsed)
        except Exception as e:
            last_error = e

    if collected:
        return collected

    try:
        body_all = '<GetFiloAracKonum_json xmlns="http://tempuri.org/" />'
        all_vehicles = soap_post_json(FLEET_URL, "GetFiloAracKonum_json", body_all)
        for item in all_vehicles:
            parsed = extract_vehicle_fields(item)
            if not parsed or not route_matches(parsed["hat_kodu"], target_routes):
                continue
            key = (parsed["kapi_no"], parsed["hat_kodu"], parsed["ts"])
            if key not in seen_keys:
                seen_keys.add(key)
                collected.append(parsed)
        return collected
    except Exception as e:
        raise last_error or e


def classify_vehicle_status(dist_km: float, state: Optional[dict]) -> tuple[str, dict]:
    """Mesafe geçmişine göre aracı GEÇMEKTE / GELİYOR / GEÇTİ / UZAKLAŞIYOR olarak sınıflandırır."""
    prev_dist = state["last_dist"] if state else None
    was_at_stop = state["was_at_stop"] if state else False

    now_at_stop = dist_km <= AT_STOP_RADIUS_KM
    new_state = {
        "last_dist": dist_km,
        "was_at_stop": was_at_stop or now_at_stop,
    }

    if now_at_stop:
        return "GEÇMEKTE", new_state
    if prev_dist is None:
        return "İLK GÖRÜŞ", new_state

    diff = dist_km - prev_dist
    if diff < -TREND_EPSILON_KM:
        return "GELİYOR", new_state
    if diff > TREND_EPSILON_KM:
        if was_at_stop:
            return "GEÇTİ", new_state
        return "UZAKLAŞIYOR", new_state
    return "BEKLİYOR", new_state


def process_vehicles(
    vehicles: list[dict],
    stop_lat: float,
    stop_lon: float,
    vehicle_states: dict[str, dict],
) -> list[dict]:
    """Araç listesini mesafe, ETA ve durum bilgisiyle zenginleştirip sıralar."""
    status_order = {"GEÇMEKTE": 0, "GELİYOR": 1, "İLK GÖRÜŞ": 2, "BEKLİYOR": 3, "UZAKLAŞIYOR": 4, "GEÇTİ": 5}
    results = []

    for v in vehicles:
        dist_km = haversine_km(v["lat"], v["lon"], stop_lat, stop_lon)
        if dist_km > MAX_DISTANCE_KM:
            continue

        state_key = f"{v['hat_kodu']}:{v['kapi_no']}"
        status, new_state = classify_vehicle_status(dist_km, vehicle_states.get(state_key))
        vehicle_states[state_key] = new_state

        eta_min = estimate_eta_minutes(dist_km, v["speed"])
        results.append({
            **v,
            "dist_km": dist_km,
            "eta_min": eta_min,
            "status": status,
        })

    results.sort(key=lambda r: (status_order.get(r["status"], 9), r["eta_min"]))
    return results


def print_soap_results(results: list[dict], routes: list[str], now_str: str) -> None:
    print(f"\n[{now_str}] [Kaynak: SOAP] Hatlar: {', '.join(routes)} | Menzildeki Araçlar: {len(results)}")
    if not results:
        print("  Bu hatlarda şu an takip menzilinde canlı araç verisi yok.")
        return

    for r in results:
        eta_text = "Durakta" if r["status"] == "GEÇMEKTE" else f"~{r['eta_min']:4.1f} dk"
        print(
            f"  Hat: {r['hat_kodu']:<6} | Kapı: {r['kapi_no']:<6} | {eta_text:<8} | "
            f"Mesafe: {r['dist_km']:4.2f} km | Hız: {r['speed']:3.0f} km/s | "
            f"Durum: {r['status']:<11} | Son Sinyal: {r['ts']}"
        )


def web_arrival_matches(item: dict, target_routes: list[str]) -> bool:
    """Web satırını hedef hat koduna göre süzer (19T / 19T-1 kalkış adı fark etmeksizin kabul edilir)."""
    code = str(item.get("hat_kodu", "")).strip().upper()
    if not code:
        return False
    return route_matches(code, target_routes)


def print_web_results(arrivals: list[dict], target_routes: list[str], now_str: str, unavailable_msg: Optional[str]) -> None:
    filtered = [a for a in arrivals if web_arrival_matches(a, target_routes)]
    print(f"\n[{now_str}] [Kaynak: iett.istanbul] Hatlar: {', '.join(target_routes)} | Eşleşen Satır: {len(filtered)}")
    if unavailable_msg:
        print(f"  Durum: {unavailable_msg}")
    if not filtered:
        if not unavailable_msg:
            print("  Web kaynağında şu an eşleşen canlı varış bilgisi yok.")
        return

    for item in filtered:
        print(f"  Hat: {item['hat_kodu']:<6} | {item['info']}")


def parse_chat_ids(chat_id_value) -> list[str]:
    """Tekli, virgülle/boşlukla ayrılmış veya liste biçimindeki Telegram chat_id değerlerini ayırır."""
    if isinstance(chat_id_value, list):
        raw_items = [str(x).strip() for x in chat_id_value]
    else:
        raw_items = re.split(r"[,;\s]+", str(chat_id_value or "").strip())
    return [x for x in raw_items if x]


def load_telegram_credentials(config_path: Optional[Path] = None) -> tuple[str, str]:
    """Önce ortam değişkenlerinden, yoksa config.json dosyasından Telegram bilgilerini okur."""
    token = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
    chat_id = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
    if token and chat_id:
        return token, chat_id

    path = config_path or DEFAULT_CONFIG_PATH
    if path.exists():
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
            token = token or str(data.get("TELEGRAM_BOT_TOKEN", "")).strip()
            raw_cid = data.get("TELEGRAM_CHAT_ID", "")
            if not chat_id:
                chat_id = ",".join(parse_chat_ids(raw_cid))
        except Exception as e:
            print(f"[Uyarı] Config dosyası okunamadı ({path}): {e}")

    return token, chat_id


def send_telegram_message(text: str, token: str, chat_id: str, timeout: int = 15) -> bool:
    """Telegram Bot API ile bir veya birden fazla chat_id'ye mesaj gönderir."""
    chat_ids = parse_chat_ids(chat_id)
    if not token or not chat_ids:
        print("[Uyarı] Telegram token veya chat_id eksik; mesaj gönderilmedi.")
        return False

    url = f"https://api.telegram.org/bot{token}/sendMessage"
    any_ok = False
    for cid in chat_ids:
        try:
            resp = requests.post(
                url,
                json={
                    "chat_id": cid,
                    "text": text,
                    "disable_web_page_preview": True,
                },
                timeout=timeout,
            )
            if resp.status_code != 200:
                print(f"[Uyarı] Telegram API hatası (chat_id={cid}, HTTP {resp.status_code}): {resp.text[:200]}")
            else:
                any_ok = True
        except Exception as e:
            print(f"[Uyarı] Telegram mesajı gönderilemedi (chat_id={cid}): {e}")
    return any_ok


def parse_time_window(window_str: str) -> tuple[dtime, dtime]:
    """'06:50-08:00' biçimindeki saat aralığını (start, end) olarak döner."""
    parts = window_str.strip().split("-")
    if len(parts) != 2:
        raise ValueError(f"Geçersiz saat aralığı: {window_str} (ör. 06:50-08:00)")
    sh, sm = (int(x) for x in parts[0].strip().split(":"))
    eh, em = (int(x) for x in parts[1].strip().split(":"))
    return dtime(sh, sm), dtime(eh, em)


def is_in_tracking_window(
    now: datetime,
    start: dtime,
    end: dtime,
    skip_sunday: bool = False,
    weekdays_only: bool = False,
) -> bool:
    """Gün (hafta içi / Pazar hariç) ve saat penceresi kontrolü."""
    if weekdays_only and now.weekday() >= 5:
        return False
    if skip_sunday and now.weekday() == 6:
        return False
    current = now.time()
    if start <= end:
        return start <= current <= end
    # Gece yarısını aşan pencere desteği
    return current >= start or current <= end


def extract_eta_from_web_info(info: str) -> tuple[Optional[int], Optional[str]]:
    """'(10:12) 24 dk' gibi metinden (dakika, saat) değerlerini ayıklar."""
    time_m = re.search(r"\((\d{1,2}:\d{2})\)", info)
    min_m = re.search(r"(\d+)\s*dk", info, re.IGNORECASE)
    minutes = int(min_m.group(1)) if min_m else None
    clock = time_m.group(1) if time_m else None
    return minutes, clock


def format_web_arrival_message(
    item: dict,
    stop_name_short: str = "Ataşehir İlçe Milli Eğitim",
    display_route: Optional[str] = None,
) -> str:
    """Telegram için ilkokul çocuğunun bile bir bakışta anlayacağı sade mesaj üretir."""
    route = display_route or item["hat_kodu"]
    minutes, clock = extract_eta_from_web_info(item["info"])
    if minutes is not None:
        if minutes <= 1:
            return (
                f"🚌 {route} otobüsü durağa geldi!\n"
                f"⏰ Hemen durakta (1 dakika içinde)\n"
                f"📍 {stop_name_short} durağı"
            )
        clock_part = f" (saat {clock} gibi)" if clock else ""
        if minutes > 10:
            return (
                f"🚌 {route} seferi listede!\n"
                f"⏰ Yaklaşık {minutes} dakika sonra durakta (saat {clock} gibi)\n"
                f"📍 {stop_name_short} durağı"
                if clock
                else f"🚌 {route} seferi listede!\n"
                f"⏰ Yaklaşık {minutes} dakika sonra durakta\n"
                f"📍 {stop_name_short} durağı"
            )
        if minutes <= 5:
            clock_str = f" (saat {clock} gibi)" if clock else ""
            return (
                f"🚌 Otobüs {minutes} dk sonra durakta{clock_str}\n"
                f"📍 {stop_name_short} durağı"
            )
        return (
            f"🚌 Otobüs yolu yarıladı, geliyor!\n"
            f"⏰ Yaklaşık {minutes} dk sonra durakta{clock_part}\n"
            f"📍 {stop_name_short} durağı"
        )
    return (
        f"🚌 {route} otobüsü geliyor!\n"
        f"⏰ {item['info']}\n"
        f"📍 {stop_name_short} durağı"
    )


def format_vehicle_alert(r: dict, stop_code: str, stop_label: str, event_label: str) -> str:
    """Telegram için ilkokul çocuğunun bile bir bakışta anlayacağı sade araç bildirimi üretir."""
    short_stop = stop_label.split(" - ")[0].split(" (")[0].title()
    route = r["hat_kodu"]
    if r["status"] == "GEÇMEKTE":
        headline = f"🚌 {route} otobüsü durağa geldi!"
        when = "⏰ Şu an durakta"
    elif r["status"] == "GEÇTİ":
        headline = f"🚌 {route} otobüsü durağı geçti."
        when = "⏰ Az önce geçti"
    else:
        mins = max(1, round(r["eta_min"]))
        headline = f"🚌 {route} otobüsü geliyor!"
        when = f"⏰ Yaklaşık {mins} dakika sonra durakta"

    maps_link = f"https://www.google.com/maps?q={r['lat']:.6f},{r['lon']:.6f}"
    return f"{headline}\n{when}\n📍 {short_stop} durağı\n🗺 Haritada gör: {maps_link}"


class WebAlertTracker:
    """iett.istanbul web modunda sadece yola çıktı (2. durak), 10/5 dk, 2 durak ötede ve gitti anlarında bildirim üretir."""

    def __init__(self, thresholds_min: tuple[int, ...] = (10, 5)):
        self.thresholds_min = tuple(sorted(thresholds_min, reverse=True))
        self.current_day: Optional[str] = None
        self.sent_events: set[str] = set()
        self.last_min_eta: Optional[int] = None
        self.saw_bus_close: bool = False
        self.saw_depart_close_map: dict[str, bool] = {}
        self.saw_prev2_close: bool = False

    def _reset_if_new_day(self, now: datetime) -> None:
        day_key = now.strftime("%Y-%m-%d")
        if self.current_day != day_key:
            self.current_day = day_key
            self.sent_events.clear()
            self.last_min_eta = None
            self.saw_bus_close = False
            self.saw_depart_close_map.clear()
            self.saw_prev2_close = False

    def check_departed(
        self,
        dep_filtered: list[dict],
        dep_stop_name: str,
        target_stop_name: str,
        now: datetime,
        data_valid: bool,
        display_route: str = "19T-1",
        approx_offset_min: int = 3,
    ) -> Optional[str]:
        """3., 5. veya 7. duraktan herhangi birinde otobüsü teyit edip tahmini kalkış saatiyle bildirir."""
        self._reset_if_new_day(now)
        if (
            not data_valid
            or "departed" in self.sent_events
            or "two_stops" in self.sent_events
            or "passed" in self.sent_events
        ):
            return None

        depart_time_str = (now - timedelta(minutes=approx_offset_min)).strftime("%H:%M")

        def _make_msg(note: str) -> str:
            self.sent_events.add("departed")
            return (
                f"🚌 {display_route} ~{depart_time_str} civarı kalktı!\n"
                f"📍 Teyit: {dep_stop_name} ({note})\n"
                f"🎯 Hedef: {target_stop_name} durağı"
            )

        prev_close = self.saw_depart_close_map.get(dep_stop_name, False)

        if dep_filtered:
            etas = []
            for item in dep_filtered:
                mins, _ = extract_eta_from_web_info(item["info"])
                etas.append(mins if mins is not None else 999)
            closest_min = min(etas)

            if closest_min <= 1:
                return _make_msg("durakta")
            if closest_min <= 6:
                self.saw_depart_close_map[dep_stop_name] = True
            elif prev_close and closest_min > 10:
                return _make_msg("az önce geçti")
        elif prev_close:
            return _make_msg("az önce geçti")

        return None

    def check_two_stops_away(
        self,
        prev2_filtered: list[dict],
        prev2_stop_name: str,
        target_stop_name: str,
        now: datetime,
        data_valid: bool,
        display_route: str = "19T-1",
    ) -> Optional[str]:
        """2 durak önceki durakta (ör. 213571) otobüsün varış/geçiş anını yakalar."""
        self._reset_if_new_day(now)
        if not data_valid or "two_stops" in self.sent_events or "at_stop" in self.sent_events or "passed" in self.sent_events:
            return None

        if prev2_filtered:
            etas = []
            for item in prev2_filtered:
                mins, _ = extract_eta_from_web_info(item["info"])
                etas.append(mins if mins is not None else 999)
            closest_min = min(etas)

            if closest_min <= 1:
                self.sent_events.add("two_stops")
                return (
                    f"🚌 {display_route} otobüsü 2 durak ötede, çok yaklaştı.\n"
                    f"📍 Şu an: {prev2_stop_name} durağı\n"
                    f"⏰ Senin durağına varmak üzere ({target_stop_name})"
                )
            if closest_min <= 5:
                self.saw_prev2_close = True
            elif self.saw_prev2_close and closest_min > 10:
                self.sent_events.add("two_stops")
                return (
                    f"🚌 {display_route} otobüsü 2 durak ötede, çok yaklaştı.\n"
                    f"📍 {prev2_stop_name} durağından az önce geçti\n"
                    f"⏰ Senin durağına varmak üzere ({target_stop_name})"
                )
        elif self.saw_prev2_close:
            self.sent_events.add("two_stops")
            return (
                f"🚌 {display_route} otobüsü 2 durak ötede, çok yaklaştı.\n"
                f"📍 {prev2_stop_name} durağından az önce geçti\n"
                f"⏰ Senin durağına varmak üzere ({target_stop_name})"
            )

        return None

    def collect_alerts(
        self,
        filtered: list[dict],
        stop_name_short: str,
        now: datetime,
        data_valid: bool,
        display_route: str = "19T-1",
    ) -> list[str]:
        self._reset_if_new_day(now)
        messages: list[str] = []

        if not data_valid:
            # Sunucu 'Bu bilgi şu anda alınamıyor' dediğinde yanlış 'geçti' mesajı atma
            return messages

        if filtered:
            # En yakın aracı baz al
            etas = []
            for item in filtered:
                mins, clock = extract_eta_from_web_info(item["info"])
                etas.append((mins if mins is not None else 999, clock, item))
            etas.sort(key=lambda x: x[0])
            closest_min, closest_clock, closest_item = etas[0]

            # Eğer daha önce çok yakındaydı ve şimdi sadece çok uzak yeni bir sefer kaldıysa -> gitti
            if self.saw_bus_close and closest_min > 10 and "passed" not in self.sent_events:
                self.sent_events.add("passed")
                self.saw_bus_close = False
                messages.append(
                    f"🚌 {display_route} duraktan geçti.\n"
                    f"⏰ Durağı geçti, listeden silindi\n"
                    f"📍 {stop_name_short} durağı"
                )
                return messages

            if closest_min <= 5:
                self.saw_bus_close = True
            self.last_min_eta = closest_min

            for thr in self.thresholds_min:
                tag = f"eta_{thr}"
                if closest_min <= thr and tag not in self.sent_events:
                    self.sent_events.add(tag)
                    messages.append(format_web_arrival_message(closest_item, stop_name_short, display_route))
                    break
        else:
            # Geçerli canlı yanıtta otobüs artık yoksa ve az önce yakındaysa -> gitti
            if self.saw_bus_close and "passed" not in self.sent_events:
                self.sent_events.add("passed")
                self.saw_bus_close = False
                messages.append(
                    f"🚌 {display_route} duraktan geçti.\n"
                    f"⏰ Durağı geçti, listeden silindi\n"
                    f"📍 {stop_name_short} durağı"
                )

        return messages


class AlertTracker:
    """Aynı araç için spam yapmadan eşik bazlı bildirim üretir."""

    def __init__(self, thresholds_min: tuple[float, ...] = ALERT_THRESHOLDS_MIN):
        self.thresholds_min = tuple(sorted(thresholds_min, reverse=True))
        self.sent_events: dict[str, set[str]] = {}
        self.current_day: Optional[str] = None

    def _reset_if_new_day(self, now: datetime) -> None:
        day_key = now.strftime("%Y-%m-%d")
        if self.current_day != day_key:
            self.sent_events.clear()
            self.current_day = day_key

    def collect_alerts(self, results: list[dict], stop_code: str, stop_label: str, now: datetime) -> list[str]:
        self._reset_if_new_day(now)
        messages: list[str] = []

        for r in results:
            key = f"{r['hat_kodu']}:{r['kapi_no']}"
            sent = self.sent_events.setdefault(key, set())
            status = r["status"]
            eta = r["eta_min"]

            if status == "GEÇMEKTE":
                if "at_stop" not in sent:
                    sent.add("at_stop")
                    messages.append(format_vehicle_alert(r, stop_code, stop_label, "DURAKTA / GEÇMEKTE"))
                continue

            if status == "GEÇTİ":
                if "passed" not in sent:
                    sent.add("passed")
                    messages.append(format_vehicle_alert(r, stop_code, stop_label, "DURAĞI GEÇTİ"))
                continue

            if status in ("İLK GÖRÜŞ", "GELİYOR"):
                if "seen" not in sent:
                    sent.add("seen")
                    messages.append(format_vehicle_alert(r, stop_code, stop_label, "TAKİPTE / YAKLAŞIYOR"))
                if status == "GELİYOR":
                    for thr in self.thresholds_min:
                        tag = f"eta_{int(thr)}"
                        if eta <= thr and tag not in sent:
                            sent.add(tag)
                            messages.append(
                                format_vehicle_alert(r, stop_code, stop_label, f"{int(thr)} DAKİKA ALTI")
                            )

        return messages


def run_self_test() -> int:
    """Canlı API'ye çıkmadan tüm temel işlevleri doğrular."""
    assert tr_upper("ataşehir ilçe milli eğitim müdürlüğü") == "ATAŞEHİR İLÇE MİLLİ EĞİTİM MÜDÜRLÜĞÜ"
    assert route_matches("19T-1", ["19T"]) is True
    assert route_matches("10", ["10", "10A", "19T", "KM46"]) is True
    assert route_matches("19M", ["10", "10A", "19T", "KM46"]) is False

    # Saat penceresi, Cumartesi ve Pazar günü kontrolü
    ws, we = parse_time_window("06:50-08:00")
    assert is_in_tracking_window(datetime(2026, 12, 25, 7, 15), ws, we, weekdays_only=True) is True   # Cuma
    assert is_in_tracking_window(datetime(2026, 12, 26, 7, 15), ws, we, weekdays_only=True) is False  # Cumartesi
    assert is_in_tracking_window(datetime(2026, 12, 27, 7, 15), ws, we, weekdays_only=True) is False  # Pazar
    assert is_in_tracking_window(datetime(2026, 12, 25, 9, 0), ws, we, weekdays_only=True) is False   # Pencere dışı

    # Web HTML parser testi (kapalı ve açık durum)
    unavail, items = parse_web_station_info_html(
        "<p class='live-data-unavailable'>Bu bilgi şu anda alınamıyor. Lütfen daha sonra tekrar deneyiniz.</p>"
    )
    assert unavail and "alınamıyor" in unavail and items == []

    unavail2, items2 = parse_web_station_info_html(
        '<div class="line-item"><div class="content content-header"><p>Başlık</p></div></div>'
        '<div class="line-item"><div class="content"><span>19T</span><p>Uzunçayır</p><b>4 dk</b></div></div>'
    )
    assert unavail2 is None and len(items2) == 1 and items2[0]["hat_kodu"] == "19T"

    # Durum makinesi + AlertTracker testi (210231 koordinatları)
    stop_lat, stop_lon = KNOWN_STOPS["210231"]["lat"], KNOWN_STOPS["210231"]["lon"]
    states: dict[str, dict] = {}
    alerts = AlertTracker()
    now_dt = datetime(2026, 12, 25, 7, 10)

    tick1 = [
        {"kapi_no": "A-101", "hat_kodu": "19T-1", "lat": stop_lat + 0.008, "lon": stop_lon, "speed": 25.0, "ts": "07:10:00"},
        {"kapi_no": "A-202", "hat_kodu": "KM46", "lat": stop_lat + 0.0005, "lon": stop_lon, "speed": 0.0, "ts": "07:10:00"},
    ]
    r1 = process_vehicles(tick1, stop_lat, stop_lon, states)
    assert r1[0]["kapi_no"] == "A-202" and r1[0]["status"] == "GEÇMEKTE"
    assert r1[1]["kapi_no"] == "A-101" and r1[1]["status"] == "İLK GÖRÜŞ"
    m1 = alerts.collect_alerts(r1, "210231", "Ataşehir İlçe MEM", now_dt)
    assert len(m1) == 2

    tick2 = [
        {"kapi_no": "A-101", "hat_kodu": "19T-1", "lat": stop_lat + 0.004, "lon": stop_lon, "speed": 25.0, "ts": "07:10:25"},
        {"kapi_no": "A-202", "hat_kodu": "KM46", "lat": stop_lat - 0.003, "lon": stop_lon, "speed": 22.0, "ts": "07:10:25"},
    ]
    r2 = process_vehicles(tick2, stop_lat, stop_lon, states)
    by_kapi = {r["kapi_no"]: r for r in r2}
    assert by_kapi["A-101"]["status"] == "GELİYOR"
    assert by_kapi["A-202"]["status"] == "GEÇTİ"
    m2 = alerts.collect_alerts(r2, "210231", "Ataşehir İlçe MEM", now_dt)
    assert any("dakika sonra durakta" in m or "geldi" in m for m in m2)
    assert any("geçti" in m for m in m2)

    web_msg = format_web_arrival_message(
        {"hat_kodu": "19T", "info": "ATATÜRK BULVARI - UZUNÇAYIR METROBÜS (10:12) 24 dk"},
        display_route="19T-1",
    )
    assert "19T-1 seferi listede!" in web_msg and "24 dakika sonra durakta (saat 10:12 gibi)" in web_msg
    web_msg_close = format_web_arrival_message(
        {"hat_kodu": "19T", "info": "ATATÜRK BULVARI - UZUNÇAYIR METROBÜS (10:12) 8 dk"},
        display_route="19T-1",
    )
    assert "Otobüs yolu yarıladı, geliyor!" in web_msg_close
    web_msg_5 = format_web_arrival_message(
        {"hat_kodu": "19T", "info": "ATATÜRK BULVARI - UZUNÇAYIR METROBÜS (10:12) 5 dk"},
        display_route="19T-1",
    )
    assert "Otobüs 5 dk sonra durakta (saat 10:12 gibi)" in web_msg_5
    web_msg_now = format_web_arrival_message({"hat_kodu": "19T", "info": "ATATÜRK BULVARI (10:12) 1 dk"})
    assert "durağa geldi" in web_msg_now

    # 19T / 19T-1 eşleşmesi (kalkış adı fark etmeksizin kabul edilir, diğer hatlar elenir)
    assert web_arrival_matches({"hat_kodu": "19T", "info": "ATATÜRK BULVARI - UZUNÇAYIR METROBÜS (07:35) 12 dk"}, ["19T-1"]) is True
    assert web_arrival_matches({"hat_kodu": "19T", "info": "UZUNÇAYIR METROBÜS (07:35) 12 dk"}, ["19T-1"]) is True
    assert web_arrival_matches({"hat_kodu": "19T", "info": "FERHATPAŞA - UZUNÇAYIR (07:35) 12 dk"}, ["19T-1"]) is True
    assert web_arrival_matches({"hat_kodu": "10", "info": "BOSTANCI (07:35) 5 dk"}, ["19T-1"]) is False

    # Çoklu Telegram chat_id testi
    assert parse_chat_ids("123, 456") == ["123", "456"]
    assert parse_chat_ids("123;456 789") == ["123", "456", "789"]
    assert parse_chat_ids(["123", 456]) == ["123", "456"]

    # WebAlertTracker eşik ve yanlış-geçti önleme testi
    wt = WebAlertTracker()
    day = datetime(2026, 12, 25, 7, 15)
    # Listeye ilk girişte artık bildirim atmamalı (43 dk, 18 dk)
    assert wt.collect_alerts([{"hat_kodu": "19T", "info": "ATATÜRK BULVARI (07:35) 43 dk"}], "Ataşehir İlçe MEM", day, True) == []
    assert wt.collect_alerts([{"hat_kodu": "19T", "info": "ATATÜRK BULVARI (07:35) 18 dk"}], "Ataşehir İlçe MEM", day, True) == []
    # Hareket teyidi (3., 5. veya 7. durak: 1 dk -> kalktı)
    assert wt.check_departed([{"hat_kodu": "19T", "info": "ATATÜRK BULVARI (07:18) 3 dk"}], "Akdeniz Caddesi", "Ataşehir İlçe MEM", day, True, approx_offset_min=2) is None
    dep_msg = wt.check_departed([{"hat_kodu": "19T", "info": "ATATÜRK BULVARI (07:18) 1 dk"}], "Akdeniz Caddesi", "Ataşehir İlçe MEM", day, True, approx_offset_min=2)
    assert dep_msg and "kalktı" in dep_msg and "Akdeniz Caddesi" in dep_msg and "07:13" in dep_msg
    assert wt.check_departed([{"hat_kodu": "19T", "info": "ATATÜRK BULVARI (07:18) 1 dk"}], "Akdeniz Caddesi", "Ataşehir İlçe MEM", day, True, approx_offset_min=2) is None
    # 10 dk, 5 dk ve gitti
    assert len(wt.collect_alerts([{"hat_kodu": "19T", "info": "ATATÜRK BULVARI (07:35) 10 dk"}], "Ataşehir İlçe MEM", day, True)) == 1
    assert wt.collect_alerts([{"hat_kodu": "19T", "info": "ATATÜRK BULVARI (07:35) 9 dk"}], "Ataşehir İlçe MEM", day, True) == []
    assert len(wt.collect_alerts([{"hat_kodu": "19T", "info": "ATATÜRK BULVARI (07:35) 5 dk"}], "Ataşehir İlçe MEM", day, True)) == 1
    # Sunucu geçici olarak hata verdiğinde yanlış 'gitti' atmamalı
    assert wt.collect_alerts([], "Ataşehir İlçe MEM", day, False) == []
    # 2 dk ve 1 dk kala artık bildirim atmamalı
    assert wt.collect_alerts([{"hat_kodu": "19T", "info": "ATATÜRK BULVARI (07:35) 2 dk"}], "Ataşehir İlçe MEM", day, True) == []
    assert wt.collect_alerts([{"hat_kodu": "19T", "info": "ATATÜRK BULVARI (07:35) 1 dk"}], "Ataşehir İlçe MEM", day, True) == []
    passed_msgs = wt.collect_alerts([], "Ataşehir İlçe MEM", day, True)
    assert len(passed_msgs) == 1 and "duraktan geçti" in passed_msgs[0]

    # Hareket teyidi (3., 5. veya 7. duraktan 5 dk -> listeden doğrudan silinme senaryosu)
    wt_skip = WebAlertTracker()
    assert wt_skip.check_departed([{"hat_kodu": "19T", "info": "ATATÜRK BULVARI (12:57) 5 dk"}], "48. Sokak", "Ataşehir İlçe MEM", day, True, approx_offset_min=4) is None
    dep_skip_msg = wt_skip.check_departed([], "48. Sokak", "Ataşehir İlçe MEM", day, True, approx_offset_min=4)
    assert dep_skip_msg and "kalktı" in dep_skip_msg and "48. Sokak" in dep_skip_msg

    # 2 durak öncesi (Dilek Sabancı Cd.) bildirim testi
    wt2 = WebAlertTracker()
    assert wt2.check_two_stops_away([{"hat_kodu": "19T", "info": "ATATÜRK BULVARI (07:32) 3 dk"}], "Dilek Sabancı Caddesi", "Ataşehir İlçe MEM", day, True) is None
    two_msg = wt2.check_two_stops_away([{"hat_kodu": "19T", "info": "ATATÜRK BULVARI (07:32) 1 dk"}], "Dilek Sabancı Caddesi", "Ataşehir İlçe MEM", day, True)
    assert two_msg and "2 durak ötede" in two_msg and "Dilek Sabancı Caddesi" in two_msg
    # Aynı gün tekrar atmamalı
    assert wt2.check_two_stops_away([{"hat_kodu": "19T", "info": "ATATÜRK BULVARI (07:32) 1 dk"}], "Dilek Sabancı Caddesi", "Ataşehir İlçe MEM", day, True) is None

    print("SELF-TEST PASS (210231, Türkçe normalizasyon, Pazar/pencere kontrolü, web parser, ETA ve Telegram eşikleri doğrulandı)")
    print_soap_results(r2, DEFAULT_ROUTES, "SIM-07:10:25")
    return 0


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Ataşehir İlçe Milli Eğitim Müdürlüğü (210231) çift kaynaklı İETT canlı takip ve Telegram bildirim aracı"
    )
    parser.add_argument(
        "--stop",
        default=DEFAULT_STOP_CODE,
        help=f"Durak kodu (varsayılan: {DEFAULT_STOP_CODE} - Ataşehir İlçe MEM)",
    )
    parser.add_argument(
        "--routes",
        default="",
        help="Virgülle ayrılmış hat kodları (boşsa durağa göre iett.istanbul veya bilinen hatlar kullanılır)",
    )
    parser.add_argument(
        "--interval",
        type=int,
        default=POLL_INTERVAL_SEC,
        help=f"Yenileme sıklığı (saniye, varsayılan: {POLL_INTERVAL_SEC})",
    )
    parser.add_argument(
        "--window",
        default="",
        help="Takip saat penceresi (ör. 06:50-08:00). Boşsa sürekli takip yapar.",
    )
    parser.add_argument(
        "--skip-sunday",
        action="store_true",
        help="Pazar günleri takip ve bildirim yapma",
    )
    parser.add_argument(
        "--weekdays-only",
        action="store_true",
        help="Sadece iş günleri (Pazartesi–Cuma) takip ve bildirim yap",
    )
    parser.add_argument(
        "--notify-telegram",
        action="store_true",
        help="Eşik geçişlerinde Telegram bildirimi gönder (TELEGRAM_BOT_TOKEN / TELEGRAM_CHAT_ID veya config.json)",
    )
    parser.add_argument(
        "--config",
        default="",
        help="Telegram bilgilerini içeren JSON dosyası yolu (varsayılan: script yanındaki config.json)",
    )
    parser.add_argument(
        "--test-telegram",
        action="store_true",
        help="Telegram bağlantısını test mesajıyla doğrula ve çık",
    )
    parser.add_argument(
        "--once",
        action="store_true",
        help="Tek tur sorgula ve çık",
    )
    parser.add_argument(
        "--skip-stop-api",
        action="store_true",
        help="SOAP durak servisine sormadan doğrudan bilinen koordinatları kullan",
    )
    parser.add_argument(
        "--health-alert-at",
        default="",
        help="Belirtilen saate kadar (ör. 07:20) İETT'den hiç geçerli veri gelmezse Telegram'a 1 kez uyarı atar",
    )
    parser.add_argument(
        "--source",
        choices=["auto", "web", "soap"],
        default="auto",
        help="Veri kaynağı: auto (önce SOAP, sonra web), web (sadece iett.istanbul), soap (sadece SOAP)",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Ağa çıkmadan örnek veriyle algoritma, pencere ve bildirim doğrulaması çalıştır",
    )
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    if args.self_test:
        return run_self_test()

    cfg_path = Path(args.config) if args.config else DEFAULT_CONFIG_PATH
    tg_token, tg_chat_id = load_telegram_credentials(cfg_path)

    if args.test_telegram:
        ok = send_telegram_message(
            "✅ İETT Takip Test Mesajı\nDurak: 210231 (Ataşehir İlçe MEM)\nHat: 19T-1",
            tg_token,
            tg_chat_id,
        )
        print("Telegram testi:", "BAŞARILI" if ok else "BAŞARISIZ")
        return 0 if ok else 1

    if args.notify_telegram and (not tg_token or not tg_chat_id):
        print(
            "[Uyarı] --notify-telegram verildi ama Telegram bilgileri eksik. "
            f"{cfg_path.name} dosyası oluşturun veya TELEGRAM_BOT_TOKEN / TELEGRAM_CHAT_ID ortam değişkenlerini ayarlayın."
        )

    window_bounds = parse_time_window(args.window) if args.window.strip() else None
    health_alert_time: Optional[dtime] = None
    if args.health_alert_at.strip():
        hh, mm = (int(x) for x in args.health_alert_at.strip().split(":"))
        health_alert_time = dtime(hh, mm)

    stop_code = str(args.stop).strip()
    stop_lat, stop_lon, stop_label = resolve_stop(
        stop_code,
        TARGET_STOP_NAME,
        skip_api=args.skip_stop_api,
    )

    if args.routes.strip():
        routes = [r.strip().upper() for r in args.routes.split(",") if r.strip()]
    else:
        try:
            web_routes = fetch_web_routes_by_station(stop_code)
            if web_routes:
                routes = [code for code, _ in web_routes]
                print(f"[Bilgi] iett.istanbul üzerinden {len(routes)} hat alındı: {', '.join(routes)}")
            else:
                routes = list(KNOWN_STOPS.get(stop_code, {}).get("routes", DEFAULT_ROUTES))
        except Exception as e:
            print(f"[Uyarı] Web hat listesi alınamadı ({e}). Bilinen hatlar kullanılıyor.")
            routes = list(KNOWN_STOPS.get(stop_code, {}).get("routes", DEFAULT_ROUTES))

    print(f"Takip Başlatıldı | Durak: {stop_label} ({stop_lat:.7f}, {stop_lon:.7f})")
    print(f"İzlenen Hatlar   | {', '.join(routes)}")
    print(f"Veri Kaynağı     | {args.source}")
    if window_bounds:
        day_rule = "Sadece İş Günleri (Pzt-Cum)" if args.weekdays_only else ("Pazar hariç" if args.skip_sunday else "Her gün")
        print(f"Saat Penceresi   | {args.window} | Günler: {day_rule}")
    print(f"Telegram         | {'Açık' if args.notify_telegram else 'Kapalı'}")
    print("-" * 92)

    vehicle_states: dict[str, dict] = {}
    alert_tracker = AlertTracker()
    web_alert_tracker = WebAlertTracker()
    health_day: Optional[str] = None
    saw_valid_web_data = False
    sent_health_alert = False

    while True:
        now = datetime.now()
        now_str = now.strftime("%H:%M:%S")

        if window_bounds and not is_in_tracking_window(
            now, window_bounds[0], window_bounds[1], skip_sunday=args.skip_sunday, weekdays_only=args.weekdays_only
        ):
            if args.once:
                print(f"[{now_str}] Takip penceresi veya gün dışında.")
                return 0
            time.sleep(60)
            continue

        if not window_bounds and (
            (args.weekdays_only and now.weekday() >= 5) or (args.skip_sunday and now.weekday() == 6)
        ):
            if args.once:
                print(f"[{now_str}] Seçili gün kuralı nedeniyle takip atlandı.")
                return 0
            time.sleep(300)
            continue

        soap_ok = False
        web_ok = False

        if args.source in ("auto", "soap"):
            try:
                vehicles = get_route_vehicles_soap(routes)
                results = process_vehicles(vehicles, stop_lat, stop_lon, vehicle_states)
                print_soap_results(results, routes, now_str)
                if args.notify_telegram and tg_token and tg_chat_id:
                    for msg in alert_tracker.collect_alerts(results, stop_code, stop_label, now):
                        send_telegram_message(msg, tg_token, tg_chat_id)
                soap_ok = True
            except Exception as soap_err:
                print(f"[{now_str}] SOAP kaynağı başarısız: {soap_err}")
                if args.source == "soap" and args.once:
                    return 2

        if not soap_ok and args.source in ("auto", "web"):
            if args.source == "auto":
                print(f"[{now_str}] İkincil kaynak (iett.istanbul) deneniyor...")
            try:
                unavailable_msg, arrivals = fetch_web_station_info(stop_code)
                print_web_results(arrivals, routes, now_str, unavailable_msg)
                filtered = [a for a in arrivals if web_arrival_matches(a, routes)]
                web_ok = bool(arrivals or not unavailable_msg)
                day_key = now.strftime("%Y-%m-%d")
                if health_day != day_key:
                    health_day = day_key
                    saw_valid_web_data = False
                    sent_health_alert = False
                if web_ok:
                    saw_valid_web_data = True
                if (
                    args.notify_telegram
                    and tg_token
                    and tg_chat_id
                    and health_alert_time is not None
                    and not saw_valid_web_data
                    and not sent_health_alert
                    and now.time() >= health_alert_time
                ):
                    sent_health_alert = True
                    short_stop = KNOWN_STOPS.get(stop_code, {}).get("name", stop_label).title()
                    send_telegram_message(
                        f"⚠️ İETT servisinden şu an bilgi alınamıyor.\n"
                        f"⏰ Saat {now.strftime('%H:%M')} oldu ama canlı durak verisi gelmedi.\n"
                        f"📍 {short_stop} durağı",
                        tg_token,
                        tg_chat_id,
                    )
                if args.notify_telegram and tg_token and tg_chat_id:
                    short_stop = KNOWN_STOPS.get(stop_code, {}).get("name", stop_label).title()
                    display_route = "19T-1" if "19T-1" in routes else (routes[0] if routes else "19T")
                    for msg in web_alert_tracker.collect_alerts(
                        filtered,
                        short_stop,
                        now,
                        data_valid=web_ok,
                        display_route=display_route,
                    ):
                        send_telegram_message(msg, tg_token, tg_chat_id)

                    # Hareket teyidi için 3., 5. ve 7. durak kontrolü (Akdeniz Cd., 48. Sokak, Kılıç Reis)
                    dep_stops = KNOWN_STOPS.get(stop_code, {}).get("depart_stops", [])
                    if (
                        dep_stops
                        and "departed" not in web_alert_tracker.sent_events
                        and "two_stops" not in web_alert_tracker.sent_events
                        and "passed" not in web_alert_tracker.sent_events
                    ):
                        for ds in dep_stops:
                            if "departed" in web_alert_tracker.sent_events:
                                break
                            try:
                                dep_unavail, dep_arrivals = fetch_web_station_info(ds["code"], retries=2)
                                dep_filtered = [a for a in dep_arrivals if web_arrival_matches(a, routes)]
                                dep_valid = bool(dep_arrivals or not dep_unavail)
                                dep_msg = web_alert_tracker.check_departed(
                                    dep_filtered,
                                    ds["name"],
                                    short_stop,
                                    now,
                                    data_valid=dep_valid,
                                    display_route=display_route,
                                    approx_offset_min=int(ds.get("approx_offset_min", 3)),
                                )
                                if dep_msg:
                                    send_telegram_message(dep_msg, tg_token, tg_chat_id)
                                    break
                            except Exception as dep_err:
                                print(f"[{now_str}] Kalkış teyit ({ds['name']}) kontrol hatası: {dep_err}")

                    # 2 durak önceki durak (ör. 213571 Dilek Sabancı Caddesi) kontrolü
                    prev2_code = KNOWN_STOPS.get(stop_code, {}).get("prev_2_stop_code")
                    prev2_name = KNOWN_STOPS.get(stop_code, {}).get("prev_2_stop_name")
                    if prev2_code and prev2_name and "two_stops" not in web_alert_tracker.sent_events and "at_stop" not in web_alert_tracker.sent_events and "passed" not in web_alert_tracker.sent_events:
                        try:
                            p2_unavail, p2_arrivals = fetch_web_station_info(prev2_code, retries=2)
                            p2_filtered = [a for a in p2_arrivals if web_arrival_matches(a, routes)]
                            p2_valid = bool(p2_arrivals or not p2_unavail)
                            p2_msg = web_alert_tracker.check_two_stops_away(
                                p2_filtered,
                                prev2_name,
                                short_stop,
                                now,
                                data_valid=p2_valid,
                                display_route=display_route,
                            )
                            if p2_msg:
                                send_telegram_message(p2_msg, tg_token, tg_chat_id)
                        except Exception as p2_err:
                            print(f"[{now_str}] 2 durak öncesi ({prev2_code}) kontrol hatası: {p2_err}")
                if args.once and unavailable_msg and not arrivals:
                    return 2
            except Exception as web_err:
                print(f"[{now_str}] Web kaynağı hatası: {web_err}")
                if args.once:
                    return 3

        if args.once:
            return 0 if (soap_ok or web_ok) else 2

        time.sleep(max(5, args.interval))


if __name__ == "__main__":
    sys.exit(main())
