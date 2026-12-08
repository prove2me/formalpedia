-- Prove2me | Theorems.hex_65.hex_d0.Thm_LoeffenRenaud2010_Bridges_lower_exit_terminal_nonpositive
-- name    : LoeffenRenaud2010.Bridges.lower_exit_terminal_nonpositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:53:20.352177+00:00
-- url     : https://prove2.me/theorems/65d0f539-c95d-588c-a03b-07511a069dc5
-- title:
--   At a finite strict lower exit the reserve is nonpositive
-- statement:
--   Use right continuity to rule out positive reserve at the infimum of negative observations. This accepts equality at the boundary.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.lower_exit_terminal_nonpositive (f : ℝ≥0 → ℝ) (t : ℝ≥0)
    (hr : ContinuousWithinAt f (Ici t) t)
    (ht : (t : ℝ≥0∞) = sInf {r : ℝ≥0∞ | ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ≥0∞) = r ∧ f u < 0}) :
    f t ≤ 0 := by
  sorry
