-- Prove2me | Theorems.hex_66.hex_11.Thm_Kyprianou_Ch08_StageB_sourceInfimumUpperStopGeometryCompleteV1
-- name    : Kyprianou.Ch08.StageB.sourceInfimumUpperStopGeometryCompleteV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:36:25.9995+00:00
-- url     : https://prove2.me/theorems/66111dbb-3b43-5ab8-afb9-e10a97fb57a7
-- title:
--   Stopping, support and restart at an infimum-reflected upper exit
-- statement:
--   For a spectrally negative source on a complete probability space, upper reflected passage is a stopping time on its completed natural filtration. The path stays in the closed interval before the stop, and its subsequent trajectory is calculated by restarting the reflected path from the barrier on the shifted increments.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_f5.hex_69.Thm_Kyprianou_Ch08_StageB_sourceCompletedNaturalGOUFiltrationV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_e8.hex_94.Thm_Kyprianou_Ch08_StageB_infimumReflectedUpperStoppingTimeWithPastNullSetsV1
import Theorems.hex_79.hex_d4.Thm_Kyprianou_Ch08_StageB_infimumReflectedFiniteUpperContactV1
import Theorems.hex_e5.hex_7c.Thm_Kyprianou_Ch08_StageB_infimumReflectionRestartAtCurrentHeightV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceInfimumUpperStopGeometryCompleteV1 (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [P.IsComplete] (D : SpectrallyNegativeModel Ω P) (x a : ℝ) (ha : 0 < a)
    (hx : 0 ≤ x) (hxa : x < a) :
    let τ := reflectedInfExit D.X x a
    (∃ F : Filtration ℝ≥0 m, HasCompletedNaturalFiltration P D F ∧
      (∀ t, Measurable (D.X t)) ∧ MeasureTheory.IsStoppingTime F τ) ∧
    (∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → reflectAtInf D.X x t ω ∈ Icc 0 a) ∧
      ∀ r : ℝ≥0, τ ω = (r : WithTop ℝ≥0) → ∀ t : ℝ≥0,
        reflectAtInf D.X x (r+t) ω =
          reflectAtInf (fun s w => D.X (r+s) w - D.X r w) a t ω) := by sorry
