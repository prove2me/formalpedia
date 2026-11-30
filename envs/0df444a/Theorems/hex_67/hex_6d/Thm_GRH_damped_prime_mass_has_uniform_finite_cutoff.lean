-- Prove2me | Theorems.hex_67.hex_6d.Thm_GRH_damped_prime_mass_has_uniform_finite_cutoff
-- name    : GRH.damped_prime_mass_has_uniform_finite_cutoff
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T02:56:53.402531+00:00
-- url     : https://prove2.me/theorems/676d58ba-2785-4048-be2a-f523a580117c
-- title:
--   An explicit finite cutoff for the damped signed prime mass
-- statement:
--   For every height k at least two and every real prime weight of absolute value at most one, the total absolute contribution past the explicit cutoff k^(12 k squared) is at most 4/k after damping by p^(-1/k squared) and clipping by min(p,k)/p.
-- source:
--   Uniform finite truncation for the signed prime-window comparison https://prove2.me/theorems/ba6d43a5-a1ac-42c8-9d2e-bf1831d487db.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.damped_prime_mass_has_uniform_finite_cutoff (k : ℕ) (hk : 2 ≤ k) (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) :
    let u := ((k:ℝ)^2)⁻¹
    let N := k^(12*k^2)
    let w := fun n : ℕ => (if n.Prime then Real.log n else 0) * b n *
      (n:ℝ)^(-u) / n * (min n k : ℕ)
    Summable w ∧ (∑' i : ℕ, |w (i+(N+1))|) ≤ 4/(k:ℝ) ∧
      |(∑' n : ℕ, w n) - ∑ n ∈ range (N+1), w n| ≤ 4/(k:ℝ) := by sorry
