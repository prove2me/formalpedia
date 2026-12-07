-- Prove2me | Theorems.hex_83.hex_5b.Thm_Kyprianou_Ch10_ProgenyClock_driver_encoded_exit_observers
-- name    : Kyprianou.Ch10.ProgenyClock.driver_encoded_exit_observers
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:54:29.628103+00:00
-- url     : https://prove2.me/theorems/835b7ea8-e70a-5c7e-a354-18e344c4f2ee
-- title:
--   The rational stopped-path observers recover both ordered Lévy exit rewards
-- statement:
--   The first cemetery is lower passage, and the upper observer gives first higher passage when earlier. Exact separation excludes finite ties.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Monotone

open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.driver_encoded_exit_observers {D : Type} [MeasurableSpace D]
    (X : Levy.PositiveJumpPaths D) (w : D) (a : ℝ) (ha : 0 < a)
    (h0 : 0 ≤ X.path 0 w) (h0a : X.path 0 w ≤ a)
    (hX : ∀ t, ContinuousWithinAt (fun s => X.path s w) (Ici t) t) :
    let V (t : Time) := encodeKilled
      (Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w)
    let low := ⨅ r : ℚ, if (V (Real.toNNReal (r : ℝ))).2 ≠ 0 then
      (Real.toNNReal (r : ℝ) : Mass) else ⊤
    let upper := ⨅ r : ℚ, if (V (Real.toNNReal (r : ℝ))).2 = 0 ∧
      a < (V (Real.toNNReal (r : ℝ))).1 then (Real.toNNReal (r : ℝ) : Mass) else ⊤
    (low = firstBelow X 0 w) ∧
    (upper < low ↔ firstAbove X a w < firstBelow X 0 w) ∧
    (low < upper ↔ firstBelow X 0 w < firstAbove X a w) ∧
    (upper < low → upper = firstAbove X a w) := by sorry
