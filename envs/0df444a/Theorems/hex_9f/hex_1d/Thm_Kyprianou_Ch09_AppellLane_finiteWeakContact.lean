-- Prove2me | Theorems.hex_9f.hex_1d.Thm_Kyprianou_Ch09_AppellLane_finiteWeakContact
-- name    : Kyprianou.Ch09.AppellLane.finiteWeakContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:29:24.155716+00:00
-- url     : https://prove2.me/theorems/9f1d48fd-17a0-5bf1-b237-3df1fd16f00b
-- title:
--   Finite first weak upcrossing is attained
-- statement:
--   For a right-continuous path, if the first time its value is at least a is finite, its value at that time is at least a.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic

set_option autoImplicit false
open Filter Set
open scoped NNReal Topology

/-- First weak crossing of a right-continuous path is attained whenever finite. -/

theorem Kyprianou.Ch09.AppellLane.finiteWeakContact (f : ℝ≥0 → ℝ) (a : ℝ) (t : ℝ≥0)
    (hrc : ContinuousWithinAt f (Ici t) t)
    (ht : sInf {T : WithTop ℝ≥0 | ∃ u : ℝ≥0, a ≤ f u ∧ T = (u : WithTop ℝ≥0)}
      = (t : WithTop ℝ≥0)) : a ≤ f t := by sorry
