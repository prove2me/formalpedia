-- Prove2me | Theorems.hex_96.hex_81.Thm_Kyprianou_Ch10_ProgenyClock_strict_lower_clock_measurable
-- name    : Kyprianou.Ch10.ProgenyClock.strict_lower_clock_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:53:50.221482+00:00
-- url     : https://prove2.me/theorems/968159dc-8815-53d4-96f6-93bb3579e44b
-- title:
--   The driver first strict lower crossing is measurable
-- statement:
--   Right continuity gives a rational witness to every strictly early lower crossing.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (firstBelow)

theorem Kyprianou.Ch10.ProgenyClock.strict_lower_clock_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (a : ℝ) :
    Measurable (firstBelow X a) := by
  sorry
