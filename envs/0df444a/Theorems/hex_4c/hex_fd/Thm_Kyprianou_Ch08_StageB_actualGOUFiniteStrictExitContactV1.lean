-- Prove2me | Theorems.hex_4c.hex_fd.Thm_Kyprianou_Ch08_StageB_actualGOUFiniteStrictExitContactV1
-- name    : Kyprianou.Ch08.StageB.actualGOUFiniteStrictExitContactV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:45:33.896903+00:00
-- url     : https://prove2.me/theorems/4cfd7f2d-cf34-54a4-a4dd-2aa95e12dee3
-- title:
--   Actual OU path makes exact finite upper contact
-- statement:
--   An OU process driven by a spectrally negative Lévy source starts at y, remains below the barrier before strict exit, and makes exact contact at every finite strict exit.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Tactic.FieldSimp
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_38.hex_6f.Thm_Kyprianou_Ch08_StageB_actualGOUIntegralPathwiseRepresentationV1
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_1b.hex_cb.Thm_Kyprianou_Ch08_StageB_gouExponentialPathCorrectionCadlagV1
import Theorems.hex_b2.hex_fe.Thm_Kyprianou_Ch08_StageB_strictUpperExitFiniteContactV1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.actualGOUFiniteStrictExitContactV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : GOUInput Ω P) (y a : ℝ) (hy : y ≤ a) :
    ∀ᵐ w ∂P, GOUPath M y 0 w = y ∧
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < GOUExit M y a w → GOUPath M y t w ≤ a) ∧
      (∀ t : ℝ≥0, GOUExit M y a w = (t : WithTop ℝ≥0) → GOUPath M y t w = a) := by sorry
