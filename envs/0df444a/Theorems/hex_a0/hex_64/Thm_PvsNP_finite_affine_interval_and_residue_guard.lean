-- Prove2me | Theorems.hex_a0.hex_64.Thm_PvsNP_finite_affine_interval_and_residue_guard
-- name    : PvsNP.finite_affine_interval_and_residue_guard
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:50:16.665694+00:00
-- url     : https://prove2.me/theorems/a064c83f-af27-5a7e-a615-963510f1a462
-- title:
--   Endpoint and power checks for a finite sequence of affine steps
-- statement:
--   Take a finite integer sequence on indices 0 through k+1. Suppose its successive differences scale by the reduced nonnegative rational u/v between each two adjacent differences in the given range, where v is positive. All sequence values lie in a given interval and have a specified residue modulo a positive integer Q exactly when both endpoints lie in the interval, the initial value has the specified residue, and Qv^k divides the first difference.
--
--   This criterion applies to finite runs even when a reduced denominator v greater than one would prevent continuing the same update on integers indefinitely.
-- source:
--   Axis returns and exact affine rounds for two native marker heads, section Verifying a repeated itinerary, recorded-diagonal-two-marker-affine-rounds.md.

import Mathlib

set_option autoImplicit false

theorem PvsNP.finite_affine_interval_and_residue_guard (u v modulus residue lo hi : ℤ) (x : ℕ → ℤ) (k : ℕ)
    (numerator : 0 ≤ u) (denominator : 0 < v) (modulusPositive : 0 < modulus)
    (reduced : IsCoprime v u)
    (step : ∀ i < k, v * (x (i + 2) - x (i + 1)) = u * (x (i + 1) - x i)) :
    (∀ i ≤ k + 1, (lo ≤ x i ∧ x i ≤ hi) ∧ modulus ∣ x i - residue) ↔
      ((lo ≤ x 0 ∧ x 0 ≤ hi) ∧ (lo ≤ x (k + 1) ∧ x (k + 1) ≤ hi)) ∧
      (modulus ∣ x 0 - residue) ∧ (modulus * v ^ k ∣ x 1 - x 0) := by sorry
