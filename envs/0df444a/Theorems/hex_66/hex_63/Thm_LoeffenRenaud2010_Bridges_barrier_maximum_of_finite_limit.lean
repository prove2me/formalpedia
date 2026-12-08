-- Prove2me | Theorems.hex_66.hex_63.Thm_LoeffenRenaud2010_Bridges_barrier_maximum_of_finite_limit
-- name    : LoeffenRenaud2010.Bridges.barrier_maximum_of_finite_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:26:21.480908+00:00
-- url     : https://prove2.me/theorems/666396c5-7f6c-5038-8569-2896b1da2c73
-- title:
--   The largest maximizing barrier exists after a crossing of the limiting value
-- statement:
--   The maximum lies in a compact interval because a finite point overtops the limiting value; the maximizing set is closed and bounded.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.barrier_maximum_of_finite_limit (F : ℝ → ℝ) (L : ℝ)
    (hC : ContinuousOn F (Ici 0))
    (hF : Tendsto F atTop (𝓝 L))
    (hcross : ∃ x ≥ (0 : ℝ), L < F x) :
    let M := {x : ℝ | 0 ≤ x ∧ ∀ y ≥ (0 : ℝ), F y ≤ F x}
    IsGreatest M (sSup M) := by
  sorry
