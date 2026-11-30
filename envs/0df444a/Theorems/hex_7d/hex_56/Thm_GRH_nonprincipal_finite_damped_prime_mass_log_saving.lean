-- Prove2me | Theorems.hex_7d.hex_56.Thm_GRH_nonprincipal_finite_damped_prime_mass_log_saving
-- name    : GRH.nonprincipal_finite_damped_prime_mass_log_saving
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T03:08:36.977144+00:00
-- url     : https://prove2.me/theorems/7d565103-6a45-4879-b8af-a8db36927ad8
-- title:
--   A uniform logarithmic saving for the finite signed prime mass at every large height
-- statement:
--   For each fixed nonprincipal Dirichlet character, the finite clipped and damped signed prime sum is bounded in absolute value by a character-dependent constant times k/(1+log k), for every integer height k at least two and every cutoff N at least k.
-- source:
--   Classical baseline for the open finite signed lower bound https://prove2.me/theorems/d173562c-76bd-5715-a132-9b0e0fa0b112.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.nonprincipal_finite_damped_prime_mass_log_saving (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k N : ℕ, 2 ≤ k → k ≤ N →
      let u := ((k:ℝ)^2)⁻¹
      |∑ n ∈ range (N+1), (if n.Prime then Real.log n else 0)*(χ (n:ZMod q)).re *
        (n:ℝ)^(-u)/n*(min n k : ℕ)| * (1+Real.log k) ≤ C*(k:ℝ) := by sorry
