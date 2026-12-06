-- Prove2me | Theorems.hex_af.hex_36.Thm_Kyprianou_Ch09_AppellLane_splitSupAtWeakContact
-- name    : Kyprianou.Ch09.AppellLane.splitSupAtWeakContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:32:11.077765+00:00
-- url     : https://prove2.me/theorems/af368232-cf02-5021-9789-fab0ce048c7e
-- title:
--   Running maximum splits at a weak first passage
-- statement:
--   If a path first meets or exceeds a level at t, its maximum through t+r equals its value at t plus the maximum of its shifted increments through r, provided the path is bounded above on the interval.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic

set_option autoImplicit false
open Filter Set
open scoped NNReal Topology

/-- Once a level has been attained for the first time, all prior values can
be omitted from the running maximum. The remaining maximum is the attained
state plus the supremum of the shifted increments. -/

theorem Kyprianou.Ch09.AppellLane.splitSupAtWeakContact (f : ℝ≥0 → ℝ) (a : ℝ) (t r : ℝ≥0)
    (hcontact : a ≤ f t) (hbefore : ∀ u : ℝ≥0, u < t → f u < a)
    (hbdd : BddAbove (f '' Iic (t + r))) :
    sSup (f '' Iic (t + r)) =
      f t + sSup ((fun u => f (t + u) - f t) '' Iic r) := by sorry
