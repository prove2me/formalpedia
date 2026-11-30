-- Prove2me | Theorems.hex_a3.hex_6a.Thm_LinearMap_IsSymmetric_eigenvectorBasis_mem_spectralSubspace
-- name    : LinearMap.IsSymmetric.eigenvectorBasis_mem_spectralSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:18.240672+00:00
-- url     : https://prove2.me/theorems/a36a09d9-31d9-5cea-8d60-7c1a26ad60d6
-- title:
--   Is Symmetric: eigenvector Basis mem spectral Subspace
-- statement:
--   The eigenbasis vectors selected by `I` belong to the corresponding spectral subspace.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L149-L153
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L149-L153

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {A B : E →ₗ[𝕜] E}

theorem LinearMap.IsSymmetric.eigenvectorBasis_mem_spectralSubspace {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) {I : Set ℝ} {i : Fin n}
    (hi : hA.eigenvalues hn i ∈ I) :
    hA.eigenvectorBasis hn i ∈ hA.spectralSubspace hn I := by sorry
