-- Prove2me | Theorems.hex_ba.hex_3c.Thm_Kyprianou_Ch08_StageB_strictLowerStoppedTimeResidualProductComplete
-- name    : Kyprianou.Ch08.StageB.strictLowerStoppedTimeResidualProductComplete
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:41:45.664559+00:00
-- url     : https://prove2.me/theorems/ba3c90a8-e699-58db-9612-fcf3e380b187
-- title:
--   Strict lower stopped time and barrier-relative deficit product
-- statement:
--   On finite strict lower passage, the actual passage time and deficit measured from the barrier are jointly independent of the entire actual fresh increment path.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_a6.hex_ee.Thm_Kyprianou_Ch08_StageB_strictLowerStoppedTimeDeficitProductComplete
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open Filter MeasureTheory ProbabilityTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- At a finite strict lower passage on a complete space, the actual
    passage time and deficit relative to the barrier have product law
    with the entire future increment path. -/

theorem Kyprianou.Ch08.StageB.strictLowerStoppedTimeResidualProductComplete {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (a : ℝ) :
    let τ := tauMinus X a
    let μ := P.restrict {w | τ w ≠ ⊤}
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X (r w+t) w-X (r w) w
    Measurable τ ∧
      μ.map (fun w => ((r w,a-X (r w) w),Y w)) =
        (μ.map (fun w => (r w,a-X (r w) w))).prod (P.map (fun w t => X t w)) := by sorry
