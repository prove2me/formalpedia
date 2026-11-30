-- Prove2me | Theorems.hex_73.hex_2a.Thm_LinearMap_IsSymmetric_eigenvectorBasis_repr_shifted_apply
-- name    : LinearMap.IsSymmetric.eigenvectorBasis_repr_shifted_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:18.420038+00:00
-- url     : https://prove2.me/theorems/732a659b-8077-591e-a14a-c6a608f9175c
-- title:
--   Is Symmetric: eigenvector Basis repr shifted apply
-- statement:
--   Coordinates of a centered self-adjoint operator in its eigenbasis.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L322-L329
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L322-L329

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

theorem LinearMap.IsSymmetric.eigenvectorBasis_repr_shifted_apply {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (c : ℝ) (x : E) (i : Fin n) :
    (hA.eigenvectorBasis hn).repr
        ((A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) x) i =
      (((hA.eigenvalues hn i - c : ℝ) : 𝕜) *
        (hA.eigenvectorBasis hn).repr x i) := by sorry
