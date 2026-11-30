-- Prove2me | Theorems.hex_ad.hex_45.Thm_NonnegativeModularForms_exists_optimal_nonnegativity_cutoff
-- name    : NonnegativeModularForms.exists_optimal_nonnegativity_cutoff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:48:40.667238+00:00
-- url     : https://prove2.me/theorems/ad456fe3-4871-4dfe-833a-40c122f180d6
-- title:
--   Nonnegative Modular Forms: exists optimal nonnegativity cutoff
-- statement:
--   For every level-one weight `k ≥ 12` divisible by four, there is a positive inclusive
--   nonnegativity cutoff which is also the greatest possible first negative Fourier-coefficient
--   index among level-one modular forms with real Fourier coefficients.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Solution.lean#L19-L69
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Solution.lean#L19-L69

import Definitions.hex_16.hex_4e.Def_Section4
import Definitions.hex_75.hex_7d.Def_NonnegativityCutoffs_Solution
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open UpperHalfPlane
open Section4.RealForms

theorem NonnegativeModularForms.exists_optimal_nonnegativity_cutoff
    (k : ℕ) (hk12 : 12 ≤ k) (hk4 : k % 4 = 0) :
    ∃ A : ℕ, 0 < A ∧
      (∀ f : ModularForm 𝒮ℒ (k : ℤ),
        (∀ n : ℕ, ((qExpansion 1 (f : ℍ → ℂ)).coeff n).im = 0) →
        (∀ n : ℕ, n ≤ A → 0 ≤ ((qExpansion 1 (f : ℍ → ℂ)).coeff n).re) →
        ∀ n : ℕ, 0 ≤ ((qExpansion 1 (f : ℍ → ℂ)).coeff n).re) ∧
      (∃ f : ModularForm 𝒮ℒ (k : ℤ),
        (∀ n : ℕ, ((qExpansion 1 (f : ℍ → ℂ)).coeff n).im = 0) ∧
        ((qExpansion 1 (f : ℍ → ℂ)).coeff A).re < 0 ∧
        ∀ m : ℕ, m < A → 0 ≤ ((qExpansion 1 (f : ℍ → ℂ)).coeff m).re) ∧
      ∀ n : ℕ,
        (∃ f : ModularForm 𝒮ℒ (k : ℤ),
          (∀ m : ℕ, ((qExpansion 1 (f : ℍ → ℂ)).coeff m).im = 0) ∧
          ((qExpansion 1 (f : ℍ → ℂ)).coeff n).re < 0 ∧
          ∀ m : ℕ, m < n → 0 ≤ ((qExpansion 1 (f : ℍ → ℂ)).coeff m).re) →
        n ≤ A := by sorry
