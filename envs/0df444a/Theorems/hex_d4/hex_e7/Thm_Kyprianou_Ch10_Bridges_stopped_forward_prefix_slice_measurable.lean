-- Prove2me | Theorems.hex_d4.hex_e7.Thm_Kyprianou_Ch10_Bridges_stopped_forward_prefix_slice_measurable
-- name    : Kyprianou.Ch10.Bridges.stopped_forward_prefix_slice_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:54:06.872972+00:00
-- url     : https://prove2.me/theorems/d4e73937-e1b1-521c-a370-3fc1b80af28a
-- title:
--   The forward Lamperti prefix is observable after an upper bound on its inverse clock
-- statement:
--   All earlier inverse clocks lie below the upper bound. The union of the coordinate observations can therefore use the measurable clamped path.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.stopped_forward_prefix_slice_measurable {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (t b r : Time) (hbr : b < r)
    (B : Set ({s : Time // s ≤ t} → Mass)) (hB : MeasurableSet B) :
    MeasurableSet[levyNaturalPast X r]
      ({w | Clock.inverse (Clock.reciprocal X.path w) (t : Mass) ≤ (b : Mass)} ∩
        {w | (fun s : {s : Time // s ≤ t} =>
          ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w)
            (s.1 : Mass)).toNNReal w)) ∈ B}) := by
  sorry
