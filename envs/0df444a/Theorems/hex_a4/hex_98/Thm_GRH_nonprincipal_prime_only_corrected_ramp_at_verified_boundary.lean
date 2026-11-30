-- Prove2me | Theorems.hex_a4.hex_98.Thm_GRH_nonprincipal_prime_only_corrected_ramp_at_verified_boundary
-- name    : GRH.nonprincipal_prime_only_corrected_ramp_at_verified_boundary
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T05:10:17.301052+00:00
-- url     : https://prove2.me/theorems/a49828df-0b2e-4537-a99b-c85a3a1dfc9c
-- title:
--   Pointwise prime-only ramp bound at the verified zero-free boundary
-- statement:
--   For each nonprincipal Dirichlet character the corrected prime-only ramp is bounded in absolute value by B times k to the power 0.8749570698 for every integer k ≥ 2.
-- source:
--   Uses the LW56e2 zero-free transport https://prove2.me/theorems/3a8f3264-d5ab-422c-8e4f-a2c0e27d6918, the published sharp ramp https://prove2.me/theorems/5fd56414-b029-4410-9f5a-fdee501f34cd and the elementary prime-power comparison https://prove2.me/theorems/922c108c-dd43-4d15-a870-c47d5fbcb184.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.nonprincipal_prime_only_corrected_ramp_at_verified_boundary (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) :
    let f := fun i : ℕ => (if i.Prime then Real.log i else 0)*(χ (i:ZMod q)).re
    let d := (deriv χ.LFunction 1 / χ.LFunction 1).re +
      ∑' i : ℕ, (if i.Prime then 0 else vonMangoldt i)*(χ (i:ZMod q)).re/i
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, 2 ≤ k →
      |(∑ i ∈ range (k+1), f i * max ((k:ℝ)/i-1) 0) + (k:ℝ)*d| ≤
        B*(k:ℝ)^(0.8749570698:ℝ) := by sorry
