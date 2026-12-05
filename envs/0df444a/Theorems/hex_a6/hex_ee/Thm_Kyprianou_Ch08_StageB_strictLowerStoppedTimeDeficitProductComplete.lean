-- Prove2me | Theorems.hex_a6.hex_ee.Thm_Kyprianou_Ch08_StageB_strictLowerStoppedTimeDeficitProductComplete
-- name    : Kyprianou.Ch08.StageB.strictLowerStoppedTimeDeficitProductComplete
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:34:14.884349+00:00
-- url     : https://prove2.me/theorems/a6eec5d7-e9e1-5f9f-8a1b-fc0a2839a4f1
-- title:
--   Strict lower passage stopped time and deficit product on complete sources
-- statement:
--   For a right-continuous Lévy process on a complete probability space, the original finite strict lower passage time and actual deficit are jointly independent of the full actual fresh increment path.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_85.hex_e7.Thm_Kyprianou_Ch08_StageB_stoppedTimeDeficitAndFuturePathProduct
import Theorems.hex_76.hex_4a.Thm_Kyprianou_Ch08_StageB_strictRuinClockMeasurableAndPredictableSurvival
import Theorems.hex_87.hex_b1.Thm_Kyprianou_Ch04_exercise49ProgressiveV6
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Measure.NullMeasurable

open Filter MeasureTheory ProbabilityTheory Set Kyprianou.Ch03 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- At the first strict lower passage of an all-path right-continuous
    Lévy process on a complete space, the actual time/value pair has
    product law with the full future increment path on finite passage. -/

theorem Kyprianou.Ch08.StageB.strictLowerStoppedTimeDeficitProductComplete {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (a : ℝ) :
    let τ := tauMinus X a
    let μ := P.restrict {w | τ w ≠ ⊤}
    let r := fun w => (τ w).untopD 0
    let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X (r w+t) w-X (r w) w
    Measurable τ ∧
      μ.map (fun w => ((r w,-X (r w) w),Y w)) =
        (μ.map (fun w => (r w,-X (r w) w))).prod (P.map (fun w t => X t w)) := by sorry
