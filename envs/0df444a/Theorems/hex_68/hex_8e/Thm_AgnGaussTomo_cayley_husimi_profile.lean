-- Prove2me | Theorems.hex_68.hex_8e.Thm_AgnGaussTomo_cayley_husimi_profile
-- name    : AgnGaussTomo.cayley_husimi_profile
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-08T22:18:57.38274+00:00
-- url     : https://prove2.me/theorems/688e9533-07ff-57d2-9188-10e710a02806
-- title:
--   Pure Gaussian realization of a displaced quadratic Husimi profile by the Cayley transform
-- statement:
--   For every real symmetric strict contraction X anticommuting with the symplectic form, and each displacement vector b, there exists a pure Gaussian state of covariance (I-X)^{-1}−I/2 and mean sqrt(2)(I-X)^{-1}b. Ratios of its overlaps against arbitrary coherent probes at sqrt(2)r and at zero are the exponential of −||r||²+rᵀXr+2bᵀr, expressed without dividing by the vacuum overlap.
-- source:
--   Arulandu, Chen, Chen, Li, and Ma, Finding Gaussian Structure in Bosonic States, Fact 2.4 and Proposition 3.15. Uses the Weyl Gaussian overlap formula and purity characterization from the BosonicResources mission.

import Mathlib
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicResources BosonicLearn Matrix
open scoped Matrix MatrixOrder

namespace AgnGaussTomo

theorem cayley_husimi_profile {n : ℕ} (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (b : (Fin n ⊕ Fin n) → ℝ)
    (hm : (1-X).PosDef) (hp : (1+X).PosDef)
    (ha : let Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0
      X*Ω=-(Ω*X)) :
    let M := 1-X
    let W := M⁻¹ - (1/2:ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    let μ := Real.sqrt 2 • (M⁻¹ *ᵥ b)
    ∃ ρ : State (Occupation (Fin n)), IsPure ρ ∧ IsGaussianState ρ μ W ∧
      ∀ (r : (Fin n ⊕ Fin n) → ℝ) (v v₀ : State (Occupation (Fin n))),
        IsGaussianState v (Real.sqrt 2 • r) ((1/2:ℝ) • 1) → IsGaussianState v₀ 0 ((1/2:ℝ) • 1) →
        (∑' i, ∑' j, ρ.coefficients i j * v.coefficients j i).re =
          (∑' i, ∑' j, ρ.coefficients i j * v₀.coefficients j i).re *
            Real.exp (-(r ⬝ᵥ r) + r ⬝ᵥ (X *ᵥ r) + 2*(b ⬝ᵥ r)) := by sorry

end AgnGaussTomo
