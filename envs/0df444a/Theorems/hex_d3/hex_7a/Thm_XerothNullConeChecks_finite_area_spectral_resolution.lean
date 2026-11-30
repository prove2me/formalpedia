-- Prove2me | Theorems.hex_d3.hex_7a.Thm_XerothNullConeChecks_finite_area_spectral_resolution
-- name    : XerothNullConeChecks.finite_area_spectral_resolution
-- status  : Proved
-- author  : @Xeroth
-- created : 2026-11-28T23:39:46.877642+00:00
-- url     : https://prove2.me/theorems/d37a8ad1-d7b5-5d55-a257-2db02b91abfc
-- title:
--   Area eigenspaces resolve a finite-dimensional diamond
-- statement:
--   A self-adjoint area endomorphism on a finite-dimensional complex Hilbert space has an orthonormal eigenbasis indexed by its dimension. All the eigenvalues are real, and every complex eigenvalue occurs on the list. Repeated list entries represent degeneracies, so the number of distinct area eigenvalues is at most the space dimension. The finite dimension of the physical sector is a premise.
-- source:
--   V. Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Section 5.2, p. 44, Eq. (5.40), https://arxiv.org/html/2611.34924v1#S5.E40

import Mathlib

theorem XerothNullConeChecks.finite_area_spectral_resolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H) (hA : A.IsSymmetric) :
    ∃ (s : Fin (Module.finrank ℂ H) → ℝ)
      (e : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H),
      (∀ i, Module.End.HasEigenvector A (s i : ℂ) (e i)) ∧
      (∀ z : ℂ, Module.End.HasEigenvalue A z → ∃ i, (s i : ℂ) = z) := by sorry
