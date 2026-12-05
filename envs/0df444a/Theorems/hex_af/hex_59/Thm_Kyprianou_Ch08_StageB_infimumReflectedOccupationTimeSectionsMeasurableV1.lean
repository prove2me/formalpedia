-- Prove2me | Theorems.hex_af.hex_59.Thm_Kyprianou_Ch08_StageB_infimumReflectedOccupationTimeSectionsMeasurableV1
-- name    : Kyprianou.Ch08.StageB.infimumReflectedOccupationTimeSectionsMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:20:19.393883+00:00
-- url     : https://prove2.me/theorems/af592ee7-4db1-54e2-852c-221247fe3638
-- title:
--   Measurability in time of the reflected killed occupation probability
-- statement:
--   For a Lévy process, a nonnegative starting height, a positive upper barrier and a Borel test set, the probability of being in that set at a given time before strict reflected exit is a measurable function of time.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_aa.hex_47.Thm_Kyprianou_Ch04_exercise49AllPathCadlagVersionV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
import Theorems.hex_31.hex_c4.Thm_Kyprianou_Ch08_StageB_reflectedInfStrictClockCountablePairsV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.infimumReflectedOccupationTimeSectionsMeasurableV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a)
    (B : Set ℝ) (hB : MeasurableSet B) :
    Measurable (fun t : ℝ≥0 =>
      P {ω | (t : WithTop ℝ≥0) < reflectedInfExit X x a ω ∧ reflectAtInf X x t ω ∈ B}) := by sorry
