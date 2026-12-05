-- Prove2me | Theorems.hex_b9.hex_c4.Thm_Kyprianou_Ch08_StageB_actual_negative_point_two_discount_means_complete
-- name    : Kyprianou.Ch08.StageB.actual_negative_point_two_discount_means_complete
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:43:51.342153+00:00
-- url     : https://prove2.me/theorems/b9c4d779-ffab-51e3-a813-0f426dccca2c
-- title:
--   Actual two-discount negative point transform on a complete sample space
-- statement:
--   For the actual spectrally negative Lévy path on its complete sample space, the joint discounted first negative point payoff equals the exponential penalty payoff at strict downcrossing. This uses the fixed-level no-early-contact law and the ordinary strict upper crossing transform.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_b4.hex_d7.Thm_Kyprianou_Ch08_StageB_actual_negative_point_clocks
import Theorems.hex_a6.hex_ee.Thm_Kyprianou_Ch08_StageB_strictLowerStoppedTimeDeficitProductComplete
import Theorems.hex_54.hex_c9.Thm_Kyprianou_Ch08_StageB_negative_point_two_discount_restart_product
import Theorems.hex_57.hex_cd.Thm_Kyprianou_Ch08_StageB_two_discount_payoffs_real_from_lintegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

/-- On the complete sample space, the actual fixed negative point and
    overshoot means agree, and both actual payoffs are measurable. -/

theorem Kyprianou.Ch08.StageB.actual_negative_point_two_discount_means_complete {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X L : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hJ : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hL : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w)))
    (hNoPos : ∀ w t, 0 < t → X t w ≤ L t w)
    (hUp : ∀ᵐ w ∂P, tauPlus X 0 w = 0)
    (p u x c : ℝ) (hp : 0 ≤ p) (hu : 0 ≤ u) (hx : 0 < x) (hc : 0 ≤ c)
    (hBefore : ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → X t w = -x → tauMinus X (-x) w ≤ (t : WithTop ℝ≥0))
    (hPass : ∀ z : ℝ, 0 ≤ z →
      (∫⁻ w, ENNReal.ofReal (discountedAt (p+u) (tauPlus X z w)) ∂P) =
        ENNReal.ofReal (Real.exp (-c*z))) :
    Measurable (hitTwoTimePayoff X p u x) ∧ Measurable (downEsscherPayoff X p c x) ∧
    (∫ w, hitTwoTimePayoff X p u x w ∂P) = ∫ w, downEsscherPayoff X p c x w ∂P := by sorry
