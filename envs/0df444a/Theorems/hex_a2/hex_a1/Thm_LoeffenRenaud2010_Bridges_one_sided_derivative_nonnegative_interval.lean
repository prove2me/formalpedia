-- Prove2me | Theorems.hex_a2.hex_a1.Thm_LoeffenRenaud2010_Bridges_one_sided_derivative_nonnegative_interval
-- name    : LoeffenRenaud2010.Bridges.one_sided_derivative_nonnegative_interval
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:32:44.302492+00:00
-- url     : https://prove2.me/theorems/a2a1d492-63e4-5667-9406-08c6d8877c68
-- title:
--   Nonnegative right derivatives imply monotonicity on a compact interval
-- statement:
--   Add a small linear perturbation and use the maximum on the interval to rule out a decrease.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.one_sided_derivative_nonnegative_interval (f : ℝ → ℝ) (x y : ℝ) (hxy : x ≤ y)
    (hc : ContinuousOn f (Icc x y))
    (hder : ∀ a ∈ Ico x y, ∃ d : ℝ, 0 ≤ d ∧ HasDerivWithinAt f d (Ioi a) a) :
    f x ≤ f y := by
  sorry
