-- Prove2me | Theorems.hex_b3.hex_0d.Thm_rogozinCompletedStableIntervalExitStoppedPathProductV1
-- name    : rogozinCompletedStableIntervalExitStoppedPathProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:49:04.365597+00:00
-- url     : https://prove2.me/theorems/b30d815d-5403-5ea7-b7de-84e796fc295a
-- title:
--   Stopped location and independent shifted path at first exit
-- statement:
--   Both one-sided strict passage clocks are stopping times for the same completed natural filtration. Apply the stopped-location strong Markov product law at their minimum on its finite event.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.7

import Theorems.hex_fc.hex_dc.Thm_MeasureTheory_StronglyAdapted_isStronglyProgressive_of_rightContinuous
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
import Theorems.hex_6a.hex_88.Thm_Kyprianou_Ch07_Bridges_strictPassageStoppingTimeComplete
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_3f.hex_50.Thm_Kyprianou_Ch04_exercise49StoppedPathProductV7
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch07
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem rogozinCompletedStableIntervalExitStoppedPathProductV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (h0 : ∀ w, X 0 w = 0)
    (hR : ∀ w t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (x : ℝ) :
    let U := firstUpOfOne X x
    let D := firstDownOfZero X x
    let τ := fun w => min (U w) (D w)
    let A := {w | τ w ≠ ⊤}
    let a := fun w => (τ w).untopD 0
    let I := fun w => -X (a w) w
    let Z := fun w r => X (a w+r) w-X (a w) w
    MeasurableSet A ∧ Measurable I ∧ Measurable Z ∧
    (P.restrict A).map (fun w => (I w,Z w)) =
      ((P.restrict A).map I).prod (P.map (fun w r => X r w)) := by sorry
