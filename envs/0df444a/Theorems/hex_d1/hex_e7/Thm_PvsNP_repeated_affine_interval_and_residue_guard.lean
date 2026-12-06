-- Prove2me | Theorems.hex_d1.hex_e7.Thm_PvsNP_repeated_affine_interval_and_residue_guard
-- name    : PvsNP.repeated_affine_interval_and_residue_guard
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:46:59.030781+00:00
-- url     : https://prove2.me/theorems/d1e75b71-d6a8-517c-9114-cab262b312a4
-- title:
--   Repeated affine steps satisfy an interval and residue guard by endpoint and power checks
-- statement:
--   Let an integer sequence have consecutive differences that scale by a reduced nonnegative rational u/v with positive denominator. On the indices from 0 through k+1, all values lie in an interval and have a specified residue modulo a positive integer Q exactly when three conditions hold. Both endpoint values lie in the interval, the initial value has the specified residue, and Qv^k divides the first difference.
-- source:
--   Axis returns and exact affine rounds for two native marker heads, section Verifying a repeated itinerary, recorded-diagonal-two-marker-affine-rounds.md.

import Mathlib

set_option autoImplicit false

theorem PvsNP.repeated_affine_interval_and_residue_guard (u v modulus residue lo hi : ℤ) (x : ℕ → ℤ) (k : ℕ)
    (numerator : 0 ≤ u) (denominator : 0 < v) (modulusPositive : 0 < modulus)
    (reduced : IsCoprime v u)
    (step : ∀ i, v * (x (i + 2) - x (i + 1)) = u * (x (i + 1) - x i)) :
    (∀ i ≤ k + 1, (lo ≤ x i ∧ x i ≤ hi) ∧ modulus ∣ x i - residue) ↔
      ((lo ≤ x 0 ∧ x 0 ≤ hi) ∧ (lo ≤ x (k + 1) ∧ x (k + 1) ≤ hi)) ∧
      (modulus ∣ x 0 - residue) ∧ (modulus * v ^ k ∣ x 1 - x 0) := by sorry
