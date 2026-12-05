-- Prove2me | Theorems.hex_c2.hex_bf.Thm_Kyprianou_Ch08_StageB_positive_discount_noncritical_overshoot
-- name    : Kyprianou.Ch08.StageB.positive_discount_noncritical_overshoot
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:59:12.75593+00:00
-- url     : https://prove2.me/theorems/c2bfa0a0-53fe-5427-88f1-3dfac8ede98b
-- title:
--   Actual overshoot identity at positive noncritical discount
-- statement:
--   For any positive discount, the exact Esscher overshoot formula extends beyond the convergence strip to every nonnegative noncritical tilt.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_8f.hex_bf.Thm_Kyprianou_Ch08_StageB_source_positive_esscher_strip
import Theorems.hex_6c.hex_95.Thm_Kyprianou_Ch08_StageB_source_laplace_exponent_real_analytic
import Theorems.hex_4a.hex_7c.Thm_Kyprianou_Ch08_StageB_overshoot_transform_regularity_source
import Theorems.hex_da.hex_11.Thm_Kyprianou_Ch08_StageB_scale_compact_tilt_regularity
import Theorems.hex_55.hex_0b.Thm_Kyprianou_Ch08_StageB_discounted_overshoot_tilt_analytic_continuation
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

/-- For positive calendar discount, the Esscher overshoot transform extends
    throughout the nonnegative tilt halfline, away from the critical ratio. -/

theorem Kyprianou.Ch08.StageB.positive_discount_noncritical_overshoot (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (x c p : ℝ) (hx : 0 < x) (hc : 0 ≤ c) (hp : 0 < p) (hne : p ≠ ψ c) :
    (∫ w, downEsscherPayoff D.X p c x w ∂P) =
      Real.exp (c*x) * (1+(p-ψ c) * (∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W p y)) -
      ((p-ψ c)/(Phi ψ p-c))*W p x := by sorry
