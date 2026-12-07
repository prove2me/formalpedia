-- Prove2me | Theorems.hex_69.hex_60.Thm_Kyprianou_Ch10_Bridges_levy_clamped_clock_evaluation_measurable
-- name    : Kyprianou.Ch10.Bridges.levy_clamped_clock_evaluation_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:09:28.344482+00:00
-- url     : https://prove2.me/theorems/696076de-3a23-5529-82b0-02a7d303a8c6
-- title:
--   The Lévy path at a capped reciprocal inverse is history measurable
-- statement:
--   Compose the capped clock with the jointly measurable path restricted to the observation horizon.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.levy_clamped_clock_evaluation_measurable
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (u : Mass) (r : Time) :
    @Measurable Ω ℝ (levyNaturalPast X r) inferInstance (fun w =>
      X.path (min (Clock.inverse (Clock.reciprocal X.path w) u) (r : Mass)).toNNReal w) := by sorry
