-- Prove2me | Theorems.hex_d8.hex_85.Thm_GRH_primitive_nonprincipal_quartic_prime_race_lower_windows
-- name    : GRH.primitive_nonprincipal_quartic_prime_race_lower_windows
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T05:13:11.817203+00:00
-- url     : https://prove2.me/theorems/d8857c0f-d02a-402d-b93e-dc0dbad95a3e
-- title:
--   Lower bounds for quartic prime races on cofinal fourth-power windows
-- statement:
--   For each primitive nonprincipal character and each exponent strictly between one half and 0.8749570698, bound the single signed prime sum through k^4 from below by minus C times k to that exponent on all fourth powers of arbitrarily late padded windows. The width and constant must remain fixed.
-- source:
--   Arithmetic input at strictly subrecord exponents for https://prove2.me/theorems/67aa0f0e-8dc0-4601-8982-550e8395066b.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.primitive_nonprincipal_quartic_prime_race_lower_windows :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ θ : ℝ, 1/2 < θ → θ < (0.8749570698:ℝ) → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
        ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧
          ∀ j : ℕ, K ≤ j → (j-1)^4 ≤ ⌊((K^4 : ℕ):ℝ)^(1+δ)⌋₊+1 →
          let k := j^4;
          -(C*(k:ℝ)^θ) ≤ ∑ p ∈ range (k^4+1) with p.Prime,
            Real.log p*(χ (p:ZMod q)).re*((k:ℝ)/(max k p:ℕ)-(k:ℝ)/(k^4:ℕ)) := by sorry
