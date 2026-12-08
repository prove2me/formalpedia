-- Prove2me | Theorems.hex_61.hex_72.Thm_AgnGaussTomo_gaussian_ordered_perturbation
-- name    : AgnGaussTomo.gaussian_ordered_perturbation
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-08T21:29:15.759+00:00
-- url     : https://prove2.me/theorems/6172f29a-499f-526f-a76c-7227e09630fc
-- title:
--   Ordered covariance and displacement perturbations for arbitrary multimode Gaussian states
-- statement:
--   For arbitrary n-mode Gaussian states with moments (m,S) and (p,T), if T-S is positive semidefinite, their trace distance is at most 2 tr(inv(S)(T-S)) + sqrt((p-m)^t inv(S)(p-m))/sqrt(2). The bound applies to mixed and squeezed states at any energy.
-- source:
--   A one-sided consequence, with relaxed constants, of Bittel, Mele, Eisert, and Mele, arXiv:2508.14979, Theorem 8, used in Arulandu, Chen, Chen, Li, and Ma, arXiv:2610.06810, Appendix A.2.1. The proof independently reduces to the published classical Gaussian covariance and displacement bounds.

import Mathlib
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
open BosonicLearn Matrix
open scoped Matrix ENNReal
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace AgnGaussTomo

theorem gaussian_ordered_perturbation {n : ℕ}
    (ρ σ : State (Occupation (Fin n))) (μ ν : Fin n ⊕ Fin n → ℝ)
    (S T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hρ : IsGaussianState ρ μ S) (hσ : IsGaussianState σ ν T) (hT : (T-S).PosSemidef) :
    traceDist σ.coefficients ρ.coefficients ≤
      ENNReal.ofReal (2*(S⁻¹*(T-S)).trace) +
      ENNReal.ofReal (Real.sqrt ((ν-μ) ⬝ᵥ (S⁻¹ *ᵥ (ν-μ))) / Real.sqrt 2) := by sorry

end AgnGaussTomo
