-- Prove2me | Theorems.hex_aa.hex_0a.Thm_LoeffenRenaud2010_Bridges_constant_left_log_transform
-- name    : LoeffenRenaud2010.Bridges.constant_left_log_transform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:23:34.684615+00:00
-- url     : https://prove2.me/theorems/aa0ab6d6-d8dc-5ece-8f97-dfef6407c9dd
-- title:
--   A function constant near negative infinity is smoothly represented in exponential coordinates
-- statement:
--   Compose with the logarithm on the positive half-line and extend by the same constant near zero.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.constant_left_log_transform (w : ℝ → ℝ) (L S : ℝ) (hC : ContDiff ℝ 2 w)
    (hN : ∀ t ≤ -L, w t = S) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∀ z, f (Real.exp z) = w z := by
  sorry
