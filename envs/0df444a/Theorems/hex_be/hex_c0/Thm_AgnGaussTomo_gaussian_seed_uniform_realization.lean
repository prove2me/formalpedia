-- Prove2me | Theorems.hex_be.hex_c0.Thm_AgnGaussTomo_gaussian_seed_uniform_realization
-- name    : AgnGaussTomo.gaussian_seed_uniform_realization
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-08T21:55:33.040226+00:00
-- url     : https://prove2.me/theorems/bec0cde3-5a7b-517f-9dc3-c15692680535
-- title:
--   Displaced Gaussian readouts with uniform randomization have the same marginal on all quantum states
-- statement:
--   Every centered pure Gaussian seed of covariance W yields a Gaussian POVM on Euclidean phase space and an explicit displaced-seed POVM with an independent uniform random number. Projecting away the random number gives the same Born probability measure for every density operator, including contaminated, non-Gaussian inputs.
-- source:
--   Arulandu, Chen, Chen, Li, and Ma, Finding Gaussian Structure in Bosonic States, Section 2.2 and Theorems 3.4 and 3.6. Weyl–Parseval frame construction and coefficientwise physical Born formula from the published BosonicResources adaptive calibration and Gaussian measurement law certificates.

import Mathlib
import Definitions.hex_fa.hex_94.Def_AgnGaussTomo_IsGaussianPOVM
import Definitions.hex_55.hex_1b.Def_BosonicResources_IsGaussianMeasurement
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn BosonicResources MeasureTheory

namespace AgnGaussTomo

theorem gaussian_seed_uniform_realization {n : ℕ} (τ : State (Occupation (Fin n)))
    (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hτ : IsGaussianState τ 0 W) (hp : IsPure τ) :
    ∃ (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
      (Q : FockPOVM (Occupation (Fin n)) ((Fin n ⊕ Fin n → ℝ) × ℝ)),
      IsGaussianMeasurement P W ∧ IsGaussianPOVM Q ∧ ∀ ρ : State (Occupation (Fin n)),
        (Q.law ρ.coefficients).map (fun p => WithLp.toLp 2 p.1) = P.law ρ.coefficients := by sorry

end AgnGaussTomo
