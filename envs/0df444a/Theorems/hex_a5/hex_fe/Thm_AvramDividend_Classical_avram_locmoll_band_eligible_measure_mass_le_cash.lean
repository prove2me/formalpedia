-- Prove2me | Theorems.hex_a5.hex_fe.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_measure_mass_le_cash
-- name    : AvramDividend.Classical.avram_locmoll_band_eligible_measure_mass_le_cash
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:16:34.580134+00:00
-- url     : https://prove2.me/theorems/a5fee4f0-2f4a-5182-bf8c-280f3888852b
-- title:
--   Finite eligible measure mass is bounded by the discounted cash times the reciprocal minimum discount
-- statement:
--   Finite eligible measure mass is bounded by the discounted cash times the reciprocal minimum discount
-- source:
--   Capped stopped source uniform envelope

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_eligible_measure_mass_le_cash
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x q : ℝ) (hq : 0 ≤ q) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D) (ω : Ω) (θ : ℝ≥0)
    (H : ℝ) (hθ : (θ : ℝ) ≤ H) :
    let S := paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ)
    let μ := (dividendMeasure D ω).restrict S
    let Cash := (∫⁻ t in S, ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω)).toReal
    (μ Set.univ).toReal ≤ Real.exp (q*H) * Cash := by sorry
