-- Prove2me | Theorems.hex_67.hex_aa.Thm_GRH_primitive_nonprincipal_ordinary_prime_prefix_average_lower_windows
-- name    : GRH.primitive_nonprincipal_ordinary_prime_prefix_average_lower_windows
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T04:12:47.519707+00:00
-- url     : https://prove2.me/theorems/67aa0f0e-8dc0-4601-8982-550e8395066b
-- title:
--   Cofinal lower bounds for a finite positive-weight average of signed prime counts
-- statement:
--   On arbitrarily late padded fourth-power windows, bound below the weighted average of ordinary signed prime-counting prefixes between k and k^((1+floor(log2 k))^2) by minus C k^theta. Keep the character and exponent fixed and use the same positive logarithmic window width at every starting scale.
-- source:
--   Ordinary prime-counting input for https://prove2.me/theorems/d173562c-76bd-5715-a132-9b0e0fa0b112.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.primitive_nonprincipal_ordinary_prime_prefix_average_lower_windows :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ θ : ℝ, 1/2 < θ → θ ≤ (0.8749570698:ℝ) → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
        ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧
          ∀ j : ℕ, K ≤ j → (j-1)^4 ≤ ⌊((K^4 : ℕ):ℝ)^(1+δ)⌋₊+1 →
          let k := j^4
          let M := k^((Nat.log 2 k+1)^2)
          let A := fun n : ℕ => ∑ i ∈ range (n+1),
            (if i.Prime then Real.log i else 0)*(χ (i:ZMod q)).re;
          -(C*(k:ℝ)^θ) ≤ (k:ℝ)*∑ n ∈ Ico k M, A n/((n:ℝ)*((n:ℝ)+1)) := by sorry
