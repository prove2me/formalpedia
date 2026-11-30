-- Prove2me | Theorems.hex_be.hex_53.Thm_AvramDividend_Classical_avram_locmoll_original_finite_horizon_cash_condexp_bound
-- name    : AvramDividend.Classical.avram_locmoll_original_finite_horizon_cash_condexp_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:12:49.41818+00:00
-- url     : https://prove2.me/theorems/be538f57-c16a-5329-a16f-383ff5948aeb
-- title:
--   Initial conditional finite-horizon dividend cash bound for original controlled unbounded-variation Lévy processes
-- statement:
--   Under the original admissible controlled unbounded-variation HJB hypotheses, discounted dividend cash on every finite closed horizon is integrable and its expectation conditional on the initial right-continuous filtration is bounded by the candidate at the initial reserve.
-- source:
--   Strengthens 429e17ca-5528-40b5-b593-7c03973d0706 using a70a7ed3-25de-58e5-8fcf-f15b4484dd7a.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem AvramDividend.Classical.avram_locmoll_original_finite_horizon_cash_condexp_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hw0 : 0 ≤ w 0)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 ≤ T) :
    let Cash : Ω → ℝ := fun ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal
    Integrable Cash P ∧
      ∀ᵐ ω ∂P, condExp (𝓕.rightCont 0) P Cash ω ≤ w x := by sorry
