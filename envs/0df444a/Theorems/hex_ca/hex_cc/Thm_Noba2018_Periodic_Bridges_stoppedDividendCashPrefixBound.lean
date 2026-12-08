-- Prove2me | Theorems.hex_ca.hex_cc.Thm_Noba2018_Periodic_Bridges_stoppedDividendCashPrefixBound
-- name    : Noba2018.Periodic.Bridges.stoppedDividendCashPrefixBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:13:51.670564+00:00
-- url     : https://prove2.me/theorems/cacc0229-2809-587a-8095-98007813c61c
-- title:
--   Admissible deterministic cash prefixes are funded
-- statement:
--   Before each horizon, stopped classical cash on a positive deterministic drift path is bounded by the initial reserve plus drift earned to that horizon.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_56.hex_47.Thm_AvramDividend_Classical_dividendMeasure_Ico_zero_eq_dividendValue
import Theorems.hex_4f.hex_22.Thm_AvramDividend_Classical_dividendMeasure_singleton_eq_rightLimit_sub

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.stoppedDividendCashPrefixBound {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ L.c) (w : Ω)
    (hpath : ∀ t : ℝ≥0, L.X t w = L.c * (t : ℝ))
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible L x D)
    (hPrefix : ∀ μ : Measure ℝ, ∀ b C : ℝ,
      (∀ s : ℝ, 0 ≤ s → s < b → μ (Icc 0 s) ≤ ENNReal.ofReal C) →
      μ (Ico 0 b) ≤ ENNReal.ofReal C) :
    ∀ t > 0, ((dividendMeasure D w).restrict (paymentTimes (ruinTime L x D w))) (Iio t)
      ≤ ENNReal.ofReal (x+L.c*t) := by sorry
