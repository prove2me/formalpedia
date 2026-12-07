-- Prove2me | Theorems.hex_86.hex_c6.Thm_Kyprianou_Ch10_Exercise102Repair_conditioned_lower_exit_weight
-- name    : Kyprianou.Ch10.Exercise102Repair.conditioned_lower_exit_weight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T03:17:48.223281+00:00
-- url     : https://prove2.me/theorems/86c650c7-ca06-5e4f-8429-9c0667109a30
-- title:
--   The conditioned density at a lower exit at y is y divided by x
-- statement:
--   With no negative jumps the lower exit contacts exactly y. The clean-history density handles y equal to zero without a boundary convention.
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

theorem Kyprianou.Ch10.Exercise102Repair.conditioned_lower_exit_weight {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (x : Time) (y : ℝ) (hy0 : 0 ≤ y) (hyx : y < (x : ℝ)) (w : Ω)
    (hStart : X.path 0 w = (x : ℝ)) (hFin : firstBelow X y w ≠ ⊤) :
    levyDensity X x (firstBelow X y w).toNNReal w = ENNReal.ofReal (y/(x : ℝ)) := by sorry
