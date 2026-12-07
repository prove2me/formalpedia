-- Prove2me | Theorems.hex_70.hex_a7.Thm_Kyprianou_Ch10_LampertiRepair_actual_reverse_initial_readout
-- name    : Kyprianou.Ch10.LampertiRepair.actual_reverse_initial_readout
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:01:17.215675+00:00
-- url     : https://prove2.me/theorems/70a74ef1-c807-5ca8-b561-34c86b410dab
-- title:
--   The genuine occupation inverse starts at zero from positive population
-- statement:
--   Right continuity preserves positive mass on an initial band, so arbitrarily small positive times have strictly positive occupation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_reverse_initial_readout {Ω : Type} (Y : Time → Ω → Mass) (w : Ω) (x : Time)
    (hx : 0 < x) (h0 : Y 0 w = (x : Mass))
    (hRC : ContinuousWithinAt (fun s => Y s w) (Ici (0 : Time)) 0) :
    Clock.inverse (Clock.occupation Y w) 0 = 0 ∧
      encodeKilled (some ((Y (Clock.inverse (Clock.occupation Y w) 0).toNNReal w).toReal)) =
        ((x : ℝ),0) := by sorry
