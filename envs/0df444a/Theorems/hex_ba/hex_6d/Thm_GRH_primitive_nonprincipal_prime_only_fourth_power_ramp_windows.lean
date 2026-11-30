-- Prove2me | Theorems.hex_ba.hex_6d.Thm_GRH_primitive_nonprincipal_prime_only_fourth_power_ramp_windows
-- name    : GRH.primitive_nonprincipal_prime_only_fourth_power_ramp_windows
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T02:11:39.819795+00:00
-- url     : https://prove2.me/theorems/ba6d43a5-a1ac-42c8-9d2e-bf1831d487db
-- title:
--   Cofinal fourth-power windows using only primes in the variable-length ramp
-- statement:
--   For each primitive nonprincipal Dirichlet character and each exponent in the required strip, seek fixed constants giving arbitrarily late windows of fourth-power sample knots. Only primes occur in the finite sum. The slope includes the absolutely convergent correction from higher prime powers. The ending convention includes the next knot needed for interpolation.
-- source:
--   Prime-only arithmetic input for the integer window target https://prove2.me/theorems/bcdc1c37-1d9b-4169-9472-b95a87c49451 and the fourth-power target https://prove2.me/theorems/eb89fe98-c71f-43f5-80e4-ae751988388e.

import Mathlib
open Finset ArithmeticFunction

theorem GRH.primitive_nonprincipal_prime_only_fourth_power_ramp_windows :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ θ : ℝ, 1/2 < θ → θ ≤ (0.8749570698:ℝ) → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
        ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧
          ∀ j : ℕ, K ≤ j → (j-1)^4 ≤ ⌊((K^4 : ℕ):ℝ)^(1+δ)⌋₊+1 →
          let k := j^4
          (∑ n ∈ range (k+1) with n.Prime, Real.log n * (χ (n:ZMod q)).re *
            max ((k:ℝ)/(n:ℝ)-1) 0) +
            (k:ℝ) * ((deriv χ.LFunction 1 / χ.LFunction 1).re +
              ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n) * (χ (n:ZMod q)).re / n) ≤
              C*(k:ℝ)^θ := by sorry
