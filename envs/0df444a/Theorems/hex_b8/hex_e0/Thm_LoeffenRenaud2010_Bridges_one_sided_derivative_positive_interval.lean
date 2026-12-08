-- Prove2me | Theorems.hex_b8.hex_e0.Thm_LoeffenRenaud2010_Bridges_one_sided_derivative_positive_interval
-- name    : LoeffenRenaud2010.Bridges.one_sided_derivative_positive_interval
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:33:08.159764+00:00
-- url     : https://prove2.me/theorems/b8e02c7f-dffb-5a36-8a8b-26227e19e591
-- title:
--   Positive right derivatives imply strict increase between interval endpoints
-- statement:
--   A maximum strictly before the right endpoint contradicts the strictly positive derivative from the right.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.one_sided_derivative_positive_interval (f : ℝ → ℝ) (x y : ℝ) (hxy : x < y)
    (hc : ContinuousOn f (Icc x y))
    (hder : ∀ a ∈ Ico x y, ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt f d (Ioi a) a) :
    f x < f y := by
  sorry
