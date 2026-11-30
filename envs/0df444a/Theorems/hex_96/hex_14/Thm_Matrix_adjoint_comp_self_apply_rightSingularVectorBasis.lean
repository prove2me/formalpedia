-- Prove2me | Theorems.hex_96.hex_14.Thm_Matrix_adjoint_comp_self_apply_rightSingularVectorBasis
-- name    : Matrix.adjoint_comp_self_apply_rightSingularVectorBasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:03:07.014285+00:00
-- url     : https://prove2.me/theorems/961422d5-cf2e-5c37-9d25-a527c8b76b92
-- title:
--   Matrix: adjoint comp self apply right Singular Vector Basis
-- statement:
--   The right singular vectors diagonalize `A†A`, with eigenvalues equal to squared singular values:
--   `A†A v_i = s_i^2 v_i`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L174-L184
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L174-L184

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.adjoint_comp_self_apply_rightSingularVectorBasis
    (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
        (A.rightSingularVectorBasis i) =
      ((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.rightSingularVectorBasis i := by sorry
