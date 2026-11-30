-- Prove2me | Theorems.hex_4c.hex_94.Thm_GRH_nonprincipal_rotated_finite_prime_race_bound_of_zero_bound
-- name    : GRH.nonprincipal_rotated_finite_prime_race_bound_of_zero_bound
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T06:20:12.296539+00:00
-- url     : https://prove2.me/theorems/4c94122b-b809-5f7a-8eaa-77f2a432a8e9
-- title:
--   Uniform rotations of finite prime races under a character zero bound
-- statement:
--   If a nonprincipal character has no zero with real part above β, for 5/8 < β < 1, each real projection of its weighted prime sum at 2 ≤ k ≤ M is at most D k^β in absolute value, uniformly in M and in the rotation of norm at most one.
-- source:
--   Cancellation for https://prove2.me/theorems/d8857c0f-d02a-402d-b93e-dc0dbad95a3e.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.nonprincipal_rotated_finite_prime_race_bound_of_zero_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (β : ℝ)
    (hβ₀ : 5/8 < β) (hβ₁ : β < 1) (hz : ∀ z : ℂ, χ.LFunction z = 0 → z.re ≤ β) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : ℂ, ‖u‖ ≤ 1 → ∀ k M : ℕ, 2 ≤ k → k ≤ M →
      |∑ p ∈ range (M+1) with p.Prime, Real.log p*(u*χ (p:ZMod q)).re*
        ((k:ℝ)/(max k p:ℕ)-(k:ℝ)/M)| ≤ D*(k:ℝ)^β := by sorry
