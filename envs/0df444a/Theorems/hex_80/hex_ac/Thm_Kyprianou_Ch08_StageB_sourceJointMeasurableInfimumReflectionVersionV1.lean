-- Prove2me | Theorems.hex_80.hex_ac.Thm_Kyprianou_Ch08_StageB_sourceJointMeasurableInfimumReflectionVersionV1
-- name    : Kyprianou.Ch08.StageB.sourceJointMeasurableInfimumReflectionVersionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:36:24.224567+00:00
-- url     : https://prove2.me/theorems/80aca712-6c0d-54e7-a168-52048475988f
-- title:
--   A jointly measurable version of a Lévy process reflected at its infimum
-- statement:
--   A nonnegative initial state and a Lévy process give an infimum-reflected process with a jointly measurable time-state version which agrees along the full path almost surely.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_aa.hex_47.Thm_Kyprianou_Ch04_exercise49AllPathCadlagVersionV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceJointMeasurableInfimumReflectionVersionV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) (x : ℝ) (hx : 0 ≤ x) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry Y) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω = reflectAtInf X x t ω := by sorry
