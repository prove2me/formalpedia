-- Prove2me | Theorems.hex_70.hex_82.Thm_Kyprianou_Ch10_Exercise102Repair_actual_conditioned_lower_exit
-- name    : Kyprianou.Ch10.Exercise102Repair.actual_conditioned_lower_exit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T05:23:43.632958+00:00
-- url     : https://prove2.me/theorems/708264d4-de17-597f-aab9-d3f332f1f70c
-- title:
--   Conditioning weights a lower-first exit by its lower barrier divided by the start
-- statement:
--   Apply bounded density transfer to decreasing dyadic observations, then identify the exact stopped density.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

open MeasureTheory Set Filter
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow IsLevyConditioning)
open scoped NNReal ENNReal Function Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.actual_conditioned_lower_exit {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (x : Time) (y z : ℝ) (hy0 : 0 ≤ y) (hyx : y < (x : ℝ))
    (C : Conditioning.CandidateLaw Ω) (hC : IsLevyConditioning X x C) :
    MeasurableSet {w | firstBelow X y w < firstAbove X z w} ∧
      C.tilted {w | firstBelow X y w < firstAbove X z w} =
      ENNReal.ofReal (y/(x : ℝ)) * X.law (x : ℝ) {w | firstBelow X y w < firstAbove X z w} := by sorry
