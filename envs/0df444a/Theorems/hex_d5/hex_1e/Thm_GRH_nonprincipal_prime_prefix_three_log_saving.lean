-- Prove2me | Theorems.hex_d5.hex_1e.Thm_GRH_nonprincipal_prime_prefix_three_log_saving
-- name    : GRH.nonprincipal_prime_prefix_three_log_saving
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T03:08:35.381905+00:00
-- url     : https://prove2.me/theorems/d51e0ecd-45a7-4a73-9e98-b2d998ebf20a
-- title:
--   Three logarithms of cancellation in signed prime prefixes for each fixed nonprincipal character
-- statement:
--   For a fixed nonprincipal Dirichlet character, the real log-weighted sum over ordinary primes through n is bounded in absolute value by C n/(1+log n)^3 for every positive integer n.
-- source:
--   The public SWPort.Davenport.siegel_walfisz_ap at https://prove2.me/theorems/49f1274c-362f-4657-98b2-44f7ce4ae50e, and the pinned Mathlib Chebyshev bound.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.nonprincipal_prime_prefix_three_log_saving (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
      |∑ i ∈ range (n+1), (if i.Prime then Real.log i else 0)*(χ (i:ZMod q)).re| *
          (1+Real.log n)^3 ≤ D*(n:ℝ) := by sorry
