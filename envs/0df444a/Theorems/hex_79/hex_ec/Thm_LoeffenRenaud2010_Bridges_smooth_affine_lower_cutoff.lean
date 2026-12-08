-- Prove2me | Theorems.hex_79.hex_ec.Thm_LoeffenRenaud2010_Bridges_smooth_affine_lower_cutoff
-- name    : LoeffenRenaud2010.Bridges.smooth_affine_lower_cutoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:00:55.915648+00:00
-- url     : https://prove2.me/theorems/79ecdba5-0007-5818-9a2d-b0749e884810
-- title:
--   A smooth lower splice leaves the active reserve band unchanged
-- statement:
--   Blend the candidate with the affine terminal minorant below zero using a smooth cutoff, preserving the order and the actual payoff bound.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.smooth_affine_lower_cutoff (w : ℝ → ℝ) (S K η : ℝ) (hη : 0 < η)
    (hC2 : ContDiffOn ℝ 2 w (Ioi (-η)))
    (hA : ∀ x, S+K*x ≤ w x) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
      (∀ x ≤ -(3*η/4), f x = S+K*x) ∧
      (∀ x ≥ -(η/2), f x = w x) ∧
      ∀ x, S+K*x ≤ f x ∧ f x ≤ w x := by
  sorry
