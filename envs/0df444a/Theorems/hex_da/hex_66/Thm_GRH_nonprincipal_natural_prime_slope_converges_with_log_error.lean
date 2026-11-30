-- Prove2me | Theorems.hex_da.hex_66.Thm_GRH_nonprincipal_natural_prime_slope_converges_with_log_error
-- name    : GRH.nonprincipal_natural_prime_slope_converges_with_log_error
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T03:22:13.686403+00:00
-- url     : https://prove2.me/theorems/da66b5eb-7fd4-5384-9f57-6dbdf0704b7d
-- title:
--   Ordinary convergence of the signed reciprocal prime slope with logarithmic error
-- statement:
--   For each fixed nonprincipal character, summing log(p) Re χ(p)/p over ordinary primes in increasing order converges to the negative corrected slope at one. The error is bounded by C/(1+log k) for every sufficiently large cutoff k.
-- source:
--   This identifies the initial signed slope in the prime-window estimates. The positive and negative parts are separately divergent by https://prove2.me/submissions/760c3acf-2000-4014-9a90-2ebcf810b4c5.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.nonprincipal_natural_prime_slope_converges_with_log_error (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    let s := fun k : ℕ => ∑ p ∈ range (k+1) with p.Prime, Real.log p*(χ (p:ZMod q)).re/p
    let d := (deriv χ.LFunction 1 / χ.LFunction 1).re +
      ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n)*(χ (n:ZMod q)).re/n
    Tendsto s atTop (𝓝 (-d)) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      |s k+d| ≤ C/(1+Real.log k) := by sorry
