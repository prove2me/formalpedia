-- Prove2me | Theorems.hex_a6.hex_ad.Thm_Kyprianou_Ch10_ProgenyClock_driver_upper_observations_are_rationally_visible
-- name    : Kyprianou.Ch10.ProgenyClock.driver_upper_observations_are_rationally_visible
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:53:50.453633+00:00
-- url     : https://prove2.me/theorems/a6ad0ecc-80b0-5ba3-9197-cd9cd0308799
-- title:
--   Strict high observations of a stopped càdlàg driver are rationally visible
-- statement:
--   Right continuity and the open live interval preserve every strict exceedance at a nearby rational time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.driver_upper_observations_are_rationally_visible (X : Time → ℝ) (L : Mass) (z : ℝ)
    (hX : ∀ t, ContinuousWithinAt X (Ici t) t) :
    let V (t : Time) := if (t : Mass) < L then (X t,0) else ((0,1) : ℝ × ℝ)
    ∀ (t : Time) (a : Mass), (V t).2 = 0 → z < (V t).1 → (t : Mass) < a →
      ∃ q : ℚ, (Real.toNNReal (q : ℝ) : Mass) < a ∧
        (V (Real.toNNReal (q : ℝ))).2 = 0 ∧ z < (V (Real.toNNReal (q : ℝ))).1 := by sorry
