-- Prove2me | Theorems.hex_67.hex_94.Thm_GRH_primitive_nonprincipal_exceptional_residue_class_race_windows
-- name    : GRH.primitive_nonprincipal_exceptional_residue_class_race_windows
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T06:22:33.881343+00:00
-- url     : https://prove2.me/theorems/6794106d-105e-45bb-8590-287d1530572b
-- title:
--   Exceptional centered residue-class lower bounds on quartic windows
-- statement:
--   For each primitive nonprincipal character and exponent between one half and 0.8749570698, assume either the exponent is at most five eighths or this character has a zero strictly to its right. Require the character-weighted reduced class discrepancies to be bounded from below on every fourth-power knot in arbitrarily late fixed-width padded windows.
-- source:
--   The remaining arithmetic estimate for https://prove2.me/theorems/d8857c0f-d02a-402d-b93e-dc0dbad95a3e.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.primitive_nonprincipal_exceptional_residue_class_race_windows :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ θ : ℝ, 1/2 < θ → θ < (0.8749570698:ℝ) →
        (θ ≤ 5/8 ∨ ∃ z : ℂ, χ.LFunction z = 0 ∧ θ < z.re) → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
        ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧
          ∀ j : ℕ, K ≤ j → (j-1)^4 ≤ ⌊((K^4 : ℕ):ℝ)^(1+δ)⌋₊+1 →
          let k := j^4;
          let w := fun p : ℕ => Real.log p*((k:ℝ)/(max k p:ℕ)-(k:ℝ)/(k^4:ℕ));
          let U := ∑ p ∈ range (k^4+1) with p.Prime, if IsUnit (p:ZMod q) then w p else 0;
          -(C*(k:ℝ)^θ) ≤ ∑ a : ZMod q, (χ a).re *
            ((∑ p ∈ range (k^4+1) with p.Prime, if a = (p:ZMod q) then w p else 0) -
            U/(q.totient:ℝ)) := by sorry
