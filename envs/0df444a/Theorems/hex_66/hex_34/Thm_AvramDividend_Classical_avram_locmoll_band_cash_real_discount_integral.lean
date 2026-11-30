-- Prove2me | Theorems.hex_66.hex_34.Thm_AvramDividend_Classical_avram_locmoll_band_cash_real_discount_integral
-- name    : AvramDividend.Classical.avram_locmoll_band_cash_real_discount_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:37:43.864373+00:00
-- url     : https://prove2.me/theorems/66346891-0b1c-57c0-8a91-7b842b0a4fd2
-- title:
--   The exact eligible discounted cash is the Bochner integral of the discount
-- statement:
--   The exact eligible discounted cash is the Bochner integral of the discount
-- source:
--   Exact physical dividend grid ledger b1fb1ecb-b85a-5b16-a96e-a6d7836b45a4

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_cash_real_discount_integral
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x q : ℝ) (hq : 0 ≤ q)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (ω : Ω) (H : ℝ≥0) :
    let μ := (dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (H : ℝ))
    let E : ℝ → ℝ := fun t => Real.exp (-(q * t))
    Integrable E μ ∧ (∫ t, E t ∂μ) =
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (H : ℝ),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal := by sorry
