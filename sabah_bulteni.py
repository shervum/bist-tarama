# =====================================================================
# FATHERPRO SABAH PİYASA BÜLTENİ (HAFTA İÇİ 09:30 TRT · TELEGRAM)
# - Güncel Dolar/TL, Euro/TL, Gram Altın, Ons Altın, Brent, BIST100, ABD
# - Otomatik Kısa Piyasa & Açılış Beklentisi + Makro Gündem Odağı
# - Güncel Ekonomi & Borsa Haberleri (Bloomberg HT · TRT Ekonomi · Google News)
# =====================================================================

import html
import logging
import os
import re
import time
import warnings
import xml.etree.ElementTree as ET
from datetime import datetime
from typing import Optional
from zoneinfo import ZoneInfo

warnings.filterwarnings("ignore")
logging.getLogger("yfinance").setLevel(logging.CRITICAL)
logging.getLogger("urllib3").setLevel(logging.CRITICAL)

import numpy as np
import requests
import yfinance as yf


ONS_TO_GRAM = 31.1034768

BIST_TATILLER = {
    # 2026
    "2026-01-01",
    "2026-03-20", "2026-03-21", "2026-03-22",
    "2026-04-23", "2026-05-01", "2026-05-19",
    "2026-05-27", "2026-05-28", "2026-05-29", "2026-05-30",
    "2026-07-15", "2026-08-30", "2026-10-29",
    # 2027
    "2027-01-01",
    "2027-03-09", "2027-03-10", "2027-03-11",
    "2027-04-23", "2027-05-01",
    "2027-05-16", "2027-05-17", "2027-05-18", "2027-05-19",
    "2027-07-15", "2027-08-30", "2027-10-29",
}


def _bist_tatil_mi(tarih) -> bool:
    return (tarih.weekday() >= 5) or (tarih.strftime("%Y-%m-%d") in BIST_TATILLER)


def _tr_lower(txt: str) -> str:
    """Turkce buyuk 'I'/'İ' harflerini combining-dot uretmeden dogru kucultme."""
    return str(txt or "").replace("İ", "i").replace("I", "ı").lower()

RSS_KAYNAKLAR = [
    ("Bloomberg HT", "https://www.bloomberght.com/rss"),
    ("TRT Ekonomi", "https://www.trthaber.com/ekonomi_articles.rss"),
    (
        "Google News",
        "https://news.google.com/rss/search?q=BIST+OR+TCMB+OR+dolar+OR+alt%C4%B1n+OR+borsa+when:1d&hl=tr&gl=TR&ceid=TR:tr",
    ),
]

MAKRO_ANAHTAR_KELIMELER = (
    "tcmb", "merkez bankası", "faiz", "enflasyon", "tüfe", "üfe", "ppk",
    "fed", "powell", "ecb", "lagarde", "tarım dışı", "istihdam", "büyüme",
    "gsyh", "cari açık", "bütçe", "fitch", "moody", "s&p", "kredi notu",
    "asgari ücret", "vergi", "ihracat", "rezerv", "kkm", "borsa", "bist",
)

ILGISIZ_KELIMELER = (
    "burç", "astroloji", "magazin", "dizi", "fragman", "futbol", "süper lig",
    "galatasaray", "fenerbahçe", "beşiktaş", "trabzonspor", "survivor",
    "hava durumu", "deprem", "trafik kazası", "uçak kazası", "iş kazası",
    "cinayet", "çekiliş", "sayısal loto",
)


def _kelime_var_mi(metin_low: str, kelimeler) -> bool:
    for k in kelimeler:
        if re.search(r"(?<![a-zçğıöşü0-9])" + re.escape(k) + r"(?![a-zçğıöşü0-9])", metin_low):
            return True
    return False


def _tg_esc(txt: str) -> str:
    return html.escape(str(txt or "").strip(), quote=False)


def _http_get(url: str, timeout: int = 14) -> Optional[requests.Response]:
    headers = {
        "User-Agent": (
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
            "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
        ),
        "Accept": "application/rss+xml, application/xml, text/xml, */*",
    }
    for deneme in range(2):
        try:
            r = requests.get(url, headers=headers, timeout=timeout)
            if r.status_code == 200 and r.content:
                return r
        except Exception:
            pass
        if deneme == 0:
            time.sleep(1.0)
    return None


def _ticker_son_ve_degisim(ticker: str) -> Optional[dict]:
    """Yahoo Finance'ten son fiyat ve onceki gun kapanisina gore % degisimi dondurur (gecici hatada 1 tekrar)."""
    for deneme in range(2):
        try:
            tk = yf.Ticker(ticker)
            hist = tk.history(period="7d", interval="1d", auto_adjust=False)
            if hist is None or hist.empty or "Close" not in hist.columns:
                if deneme == 0:
                    time.sleep(1.0)
                    continue
                return None
            closes = hist["Close"].dropna()
            if closes.empty:
                if deneme == 0:
                    time.sleep(1.0)
                    continue
                return None

            son = float(closes.iloc[-1])
            onceki = float(closes.iloc[-2]) if len(closes) >= 2 else son

            # Canli/intraday daha taze fiyat varsa fast_info'dan atomik olarak guncelle (son ve onceki eszamanli olmali)
            try:
                fi = tk.fast_info
                lp = fi["lastPrice"]
                pc = fi["previousClose"]
                if (
                    lp is not None
                    and pc is not None
                    and np.isfinite(float(lp))
                    and np.isfinite(float(pc))
                    and float(lp) > 0
                    and float(pc) > 0
                ):
                    son = float(lp)
                    onceki = float(pc)
            except Exception:
                pass

            if not (np.isfinite(son) and son > 0):
                return None
            pct = ((son / onceki - 1.0) * 100.0) if (np.isfinite(onceki) and onceki > 0) else 0.0
            return {"fiyat": son, "onceki": onceki, "pct": pct}
        except Exception:
            if deneme == 0:
                time.sleep(1.2)
                continue
            return None
    return None


def piyasa_verilerini_cek() -> dict:
    """Dolar, Euro, Ons/Gram Altin, Brent, BIST100, S&P500, Nasdaq ve DXY verilerini ceker."""
    veri = {}
    veri["usd"] = _ticker_son_ve_degisim("TRY=X")
    veri["eur"] = _ticker_son_ve_degisim("EURTRY=X")
    veri["ons"] = _ticker_son_ve_degisim("GC=F") or _ticker_son_ve_degisim("XAUUSD=X")
    veri["brent"] = _ticker_son_ve_degisim("BZ=F")
    veri["bist100"] = _ticker_son_ve_degisim("XU100.IS")
    veri["sp500"] = _ticker_son_ve_degisim("^GSPC")
    veri["nasdaq"] = _ticker_son_ve_degisim("^IXIC")
    veri["dxy"] = _ticker_son_ve_degisim("DX-Y.NYB")

    # Gram Altin (TL) = (Ons Altin * USD/TRY) / 31.1034768
    if veri["ons"] and veri["usd"]:
        g_son = (veri["ons"]["fiyat"] * veri["usd"]["fiyat"]) / ONS_TO_GRAM
        g_onc = (veri["ons"]["onceki"] * veri["usd"]["onceki"]) / ONS_TO_GRAM
        g_pct = ((g_son / g_onc - 1.0) * 100.0) if g_onc > 0 else 0.0
        veri["gram_altin"] = {"fiyat": g_son, "onceki": g_onc, "pct": g_pct}
    else:
        veri["gram_altin"] = None

    return veri


def _baslik_temizle(raw: str, kaynak: str) -> str:
    txt = html.unescape(str(raw or "")).strip()
    txt = re.sub(r"\s+", " ", txt)
    if kaynak == "Google News" and " - " in txt:
        txt = txt.rsplit(" - ", 1)[0].strip()
    return txt


def _benzer_mi(a: str, b: str) -> bool:
    wa = {w for w in re.findall(r"[a-zçğıöşü0-9]{3,}", _tr_lower(a))}
    wb = {w for w in re.findall(r"[a-zçğıöşü0-9]{3,}", _tr_lower(b))}
    if not wa or not wb:
        return False
    ortak = len(wa & wb)
    return (ortak / min(len(wa), len(wb))) >= 0.55


def haberleri_cek(maks_haber: int = 6) -> tuple:
    """RSS kaynaklarindan taze ekonomi/piyasa haberlerini ceker, makro gundem ve genel haberleri ayirir."""
    ham = []
    for kaynak, url in RSS_KAYNAKLAR:
        resp = _http_get(url, timeout=14)
        if not resp:
            print(f"[RSS] {kaynak} alinamadi, sonraki kaynak deneniyor.")
            continue
        try:
            root = ET.fromstring(resp.content)
        except Exception as e:
            print(f"[RSS] {kaynak} XML parse hatasi: {e}")
            continue

        sayac = 0
        for item in root.findall(".//item"):
            t_el = item.find("title")
            l_el = item.find("link")
            if t_el is None or not t_el.text:
                continue
            baslik = _baslik_temizle(t_el.text, kaynak)
            link = (l_el.text or "").strip() if l_el is not None else ""
            if len(baslik) < 18 or not link.startswith("http"):
                continue
            low = _tr_lower(baslik)
            if _kelime_var_mi(low, ILGISIZ_KELIMELER):
                continue
            makro_mu = _kelime_var_mi(low, MAKRO_ANAHTAR_KELIMELER)
            ham.append({"baslik": baslik, "link": link, "kaynak": kaynak, "makro": makro_mu})
            sayac += 1
            if sayac >= 20:
                break
        print(f"[RSS] {kaynak}: {sayac} haber okundu.")

    # Tekillestirme (Bloomberg HT -> TRT -> Google News onceligi korunur)
    benzersiz = []
    for h in ham:
        if any(_benzer_mi(h["baslik"], m["baslik"]) for m in benzersiz):
            continue
        benzersiz.append(h)

    makro_liste = [h for h in benzersiz if h["makro"]][:3]
    makro_basliklar = {h["baslik"] for h in makro_liste}
    genel_liste = [h for h in benzersiz if h["baslik"] not in makro_basliklar][:maks_haber]
    return makro_liste, genel_liste


def _fmt_fiyat(val: float, dec: int = 2) -> str:
    s = f"{val:,.{dec}f}"
    return s.replace(",", "_").replace(".", ",").replace("_", ".")


def _fmt_pct(pct: float) -> str:
    ok = "▲" if pct > 0.05 else ("▼" if pct < -0.05 else "•")
    return f"{ok} {pct:+.2f}%"


def kisa_beklenti_olustur(veri: dict) -> list:
    """Kuresel kapanislar, doviz ve emtia hareketinden kisa sabah piyasa beklentisi uretir."""
    maddeler = []

    sp = veri.get("sp500")
    nq = veri.get("nasdaq")
    if sp or nq:
        ort_abd = np.mean([x["pct"] for x in (sp, nq) if x])
        if ort_abd >= 0.45:
            maddeler.append(
                f"🟢 <b>Küresel Risk İştahı Pozitif:</b> ABD borsaları artıda kapattı "
                f"(ort. {ort_abd:+.2f}%); BIST 100 açılışında dış piyasa destekleyici."
            )
        elif ort_abd <= -0.45:
            maddeler.append(
                f"🔴 <b>Küresel Baskı:</b> ABD borsaları ekside kapattı "
                f"(ort. {ort_abd:+.2f}%); BIST 100 açılışında temkinli/satıcılı seyir izlenebilir."
            )
        else:
            maddeler.append(
                f"🟡 <b>Küresel Dengeli Görünüm:</b> ABD piyasaları yatay kapattı "
                f"(ort. {ort_abd:+.2f}%); BIST 100'de iç gündem ve hisse bazlı ayrışma öne çıkabilir."
            )

    ons = veri.get("ons")
    gr = veri.get("gram_altin")
    if ons and gr:
        if ons["pct"] >= 0.6:
            maddeler.append(
                f"🥇 <b>Altın Güçlü:</b> Ons altın ({ons['pct']:+.2f}%) öncülüğünde "
                f"gram altında ({_fmt_fiyat(gr['fiyat'], 0)} ₺) yukarı yönlü ivme korunuyor."
            )
        elif ons["pct"] <= -0.6:
            maddeler.append(
                f"🥇 <b>Altında Geri Çekilme:</b> Ons altındaki satış ({ons['pct']:+.2f}%) "
                f"gram altını ({_fmt_fiyat(gr['fiyat'], 0)} ₺) kısa vadede baskılıyor."
            )
        else:
            maddeler.append(
                f"🥇 <b>Altın Yatay:</b> Ons altın ({ons['pct']:+.2f}%) dengeli seyrediyor; "
                f"gram altın {_fmt_fiyat(gr['fiyat'], 0)} ₺ bandında."
            )

    usd = veri.get("usd")
    brent = veri.get("brent")
    parcalar = []
    if usd:
        if abs(usd["pct"]) >= 0.45:
            yon = "yukarı yönlü hareketli" if usd["pct"] > 0 else "gevşeme eğiliminde"
            parcalar.append(f"Dolar/TL {yon} ({usd['pct']:+.2f}%)")
        else:
            parcalar.append(f"Dolar/TL sakin ({usd['pct']:+.2f}%)")
    if brent:
        if brent["pct"] >= 1.2:
            parcalar.append(f"Brent petrol yükselişte ({brent['pct']:+.2f}% — enerji hisseleri izlenebilir)")
        elif brent["pct"] <= -1.2:
            parcalar.append(f"Brent petrol geriliyor ({brent['pct']:+.2f}% — havacılık/sanayi maliyeti için pozitif)")
        else:
            parcalar.append(f"Brent petrol yatay ({brent['pct']:+.2f}%)")
    if parcalar:
        maddeler.append("💱 <b>Döviz &amp; Petrol:</b> " + " · ".join(parcalar) + ".")

    return maddeler


def mesaj_olustur(veri: dict, makro_haberler: list, genel_haberler: list, simdi_ist: datetime) -> str:
    gunler = ["Pazartesi", "Salı", "Çarşamba", "Perşembe", "Cuma", "Cumartesi", "Pazar"]
    gun_ad = gunler[simdi_ist.weekday()]
    tarih_str = f"{simdi_ist.strftime('%d.%m.%Y')} {gun_ad} · {simdi_ist.strftime('%H:%M')}"

    satirlar = [
        f"☀️ <b>FATHERPRO · SABAH PİYASA BÜLTENİ</b>",
        f"🗓️ <i>{tarih_str}</i>",
        "",
        "━━━ <b>💱 DÖVİZ &amp; ALTIN (ANLIK)</b> ━━━",
    ]

    if veri.get("usd"):
        u = veri["usd"]
        satirlar.append(f"💵 <b>Dolar / TL:</b> {_fmt_fiyat(u['fiyat'], 4)} ₺  <i>({_fmt_pct(u['pct'])})</i>")
    if veri.get("eur"):
        e = veri["eur"]
        satirlar.append(f"💶 <b>Euro / TL:</b> {_fmt_fiyat(e['fiyat'], 4)} ₺  <i>({_fmt_pct(e['pct'])})</i>")
    if veri.get("gram_altin"):
        g = veri["gram_altin"]
        satirlar.append(f"🥇 <b>Gram Altın:</b> {_fmt_fiyat(g['fiyat'], 2)} ₺  <i>({_fmt_pct(g['pct'])})</i>")
    if veri.get("ons"):
        o = veri["ons"]
        satirlar.append(f"✨ <b>Ons Altın:</b> {_fmt_fiyat(o['fiyat'], 1)} $  <i>({_fmt_pct(o['pct'])})</i>")
    if veri.get("brent"):
        b = veri["brent"]
        satirlar.append(f"🛢️ <b>Brent Petrol:</b> {_fmt_fiyat(b['fiyat'], 2)} $  <i>({_fmt_pct(b['pct'])})</i>")

    # Borsa & Kuresel ozet satiri
    borsa_satir = []
    if veri.get("bist100"):
        x = veri["bist100"]
        borsa_satir.append(f"🏛️ <b>BIST 100 (Son Kapanış):</b> {_fmt_fiyat(x['fiyat'], 0)} <i>({_fmt_pct(x['pct'])})</i>")
    abd_parca = []
    if veri.get("sp500"):
        abd_parca.append(f"S&amp;P 500 <i>({_fmt_pct(veri['sp500']['pct'])})</i>")
    if veri.get("nasdaq"):
        abd_parca.append(f"Nasdaq <i>({_fmt_pct(veri['nasdaq']['pct'])})</i>")
    if veri.get("dxy"):
        abd_parca.append(f"DXY {_fmt_fiyat(veri['dxy']['fiyat'], 1)} <i>({_fmt_pct(veri['dxy']['pct'])})</i>")
    if abd_parca:
        borsa_satir.append("🌎 <b>Küresel:</b> " + " · ".join(abd_parca))
    if borsa_satir:
        satirlar.append("")
        satirlar.extend(borsa_satir)

    # Ekonomik kisa beklentiler
    beklentiler = kisa_beklenti_olustur(veri)
    if beklentiler:
        satirlar.append("\n━━━ <b>🧭 KISA PİYASA BEKLENTİSİ</b> ━━━")
        for m in beklentiler:
            satirlar.append(f"• {m}")

    # Makro gundem odagi
    if makro_haberler:
        satirlar.append("\n━━━ <b>📌 MAKRO &amp; PİYASA GÜNDEMİ</b> ━━━")
        for h in makro_haberler:
            href = html.escape(h["link"], quote=True)
            satirlar.append(
                f"• <a href=\"{href}\">{_tg_esc(h['baslik'])}</a> <i>({h['kaynak']})</i>"
            )

    # Guncel ekonomi haberleri
    if genel_haberler:
        satirlar.append("\n━━━ <b>📰 GÜNCEL EKONOMİ HABERLERİ</b> ━━━")
        for h in genel_haberler:
            href = html.escape(h["link"], quote=True)
            satirlar.append(
                f"• <a href=\"{href}\">{_tg_esc(h['baslik'])}</a> <i>({h['kaynak']})</i>"
            )

    satirlar.append(
        '\n🌐 <a href="https://shervum.github.io/bist-tarama/">FATHERPRO Tarama Panelini Aç ↗</a>'
        "  ·  <i>10:20'de ilk BIST taraması başlar</i>"
    )
    return "\n".join(satirlar)


def telegram_gonder(metin: str) -> bool:
    token = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
    chat_raw = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
    if not token or not chat_raw:
        print("[TG] TELEGRAM_BOT_TOKEN veya TELEGRAM_CHAT_ID eksik!")
        return False

    # 3900 karakter sinirina gore guvenli parcalama
    parcalar = []
    aktif = []
    uz = 0
    for s in metin.split("\n"):
        if aktif and uz + len(s) + 1 > 3900:
            parcalar.append("\n".join(aktif))
            aktif = [s]
            uz = len(s)
        else:
            aktif.append(s)
            uz += len(s) + 1
    if aktif:
        parcalar.append("\n".join(aktif))

    chat_ids = [c.strip() for c in chat_raw.split(",") if c.strip()]
    basarili = 0
    for cid in chat_ids:
        cid_ok = True
        for p in parcalar:
            p_ok = False
            for deneme in range(3):
                try:
                    resp = requests.post(
                        f"https://api.telegram.org/bot{token}/sendMessage",
                        json={
                            "chat_id": cid,
                            "text": p,
                            "parse_mode": "HTML",
                            "disable_web_page_preview": True,
                        },
                        timeout=15,
                    )
                    if resp.status_code == 200:
                        p_ok = True
                        break
                    if resp.status_code == 429 and deneme < 2:
                        try:
                            bekle = min(15.0, float(resp.json().get("parameters", {}).get("retry_after", 2.5)) + 0.5)
                        except Exception:
                            bekle = 2.5
                        time.sleep(bekle)
                        continue
                    if resp.status_code in (500, 502, 503, 504) and deneme < 2:
                        time.sleep(2.0 * (deneme + 1))
                        continue
                    print(f"[TG] Hata (chat {cid}): {resp.status_code} {resp.text[:160]}")
                    break
                except Exception as e:
                    if deneme < 2:
                        time.sleep(1.5 * (deneme + 1))
                        continue
                    print(f"[TG] Baglanti hatasi (chat {cid}): {str(e).replace(token, '***')}")
            if not p_ok:
                cid_ok = False
        if cid_ok:
            basarili += 1

    print(f"[TG] Sabah bulteni gonderildi | Hedef: {basarili}/{len(chat_ids)} | Parca: {len(parcalar)}")
    return basarili > 0


def main():
    simdi_ist = datetime.now(ZoneInfo("Europe/Istanbul"))
    force_holiday = os.environ.get("FORCE_HOLIDAY", "").strip().lower() in ("1", "true", "yes")
    if _bist_tatil_mi(simdi_ist.date()) and not force_holiday:
        print(f"[TAKVIM] {simdi_ist.strftime('%d.%m.%Y')} BIST tatil/hafta sonu — sabah bulteni atlandi.")
        return
    print(f"FATHERPRO Sabah Bulteni baslatiliyor ({simdi_ist.strftime('%d.%m.%Y %H:%M')} TRT)...")

    veri = piyasa_verilerini_cek()
    ozet_f = []
    for k, ad in (("usd", "USD"), ("eur", "EUR"), ("gram_altin", "GRAM"), ("ons", "ONS"), ("bist100", "BIST100")):
        if veri.get(k):
            ozet_f.append(f"{ad}:{veri[k]['fiyat']:.2f}({veri[k]['pct']:+.2f}%)")
    print("Piyasa verileri:", " | ".join(ozet_f) if ozet_f else "VERI YOK")

    makro_haberler, genel_haberler = haberleri_cek(maks_haber=6)
    print(f"Haberler hazir | Makro: {len(makro_haberler)} | Genel: {len(genel_haberler)}")

    if (not any(veri.values())) and (not makro_haberler) and (not genel_haberler):
        print("[HATA] Ne piyasa verisi ne de haber cekilebildi; bos Telegram mesaji engellendi.")
        raise SystemExit(1)

    metin = mesaj_olustur(veri, makro_haberler, genel_haberler, simdi_ist)
    ok = telegram_gonder(metin)
    if not ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
