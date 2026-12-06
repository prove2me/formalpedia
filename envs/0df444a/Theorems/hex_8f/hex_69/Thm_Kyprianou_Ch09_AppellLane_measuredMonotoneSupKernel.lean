-- Prove2me | Theorems.hex_8f.hex_69.Thm_Kyprianou_Ch09_AppellLane_measuredMonotoneSupKernel
-- name    : Kyprianou.Ch09.AppellLane.measuredMonotoneSupKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:02:37.388429+00:00
-- url     : https://prove2.me/theorems/8f690a8c-8627-59ae-a13b-292d597b0077
-- title:
--   Monotone supremum test at the actual stopping time
-- statement:
--   Use the stopped-state product law and the pathwise monotonicity of the fresh supremum on survival.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch09.B1
open scoped NNReal ENNReal

/-- For any actual extended stopping time, the monotone fresh supremum test
discounted by its time is bounded by testing the full supremum. -/

theorem Kyprianou.Ch09.AppellLane.measuredMonotoneSupKernel {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Measure (WithTop ℝ≥0)) [IsProbabilityMeasure M]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q : ℝ) (hq : 0 < q)
    (hX : SourceModel P X F)
    (hM : ∀ s : ℝ≥0, M (Ioi (s : WithTop ℝ≥0)) =
      ENNReal.ofReal (Real.exp (-q * (s : ℝ))))
    (x : ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hgmon : Monotone g)
    (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleStop F τ) :
    let T := fun w => (τ w).untopD (0 : ℝ≥0)
    let P' := P.restrict {w | τ w ≠ ⊤}
    (∫⁻ w, ENNReal.ofReal (Real.exp (-q*(T w : ℝ))) *
      (∫⁻ p : Ω × WithTop ℝ≥0, g (x + X (T w) w + expMaximum X id p) ∂(P.prod M)) ∂P')
      ≤ ∫⁻ p, g (x + expMaximum X id p) ∂(P.prod M) := by sorry
