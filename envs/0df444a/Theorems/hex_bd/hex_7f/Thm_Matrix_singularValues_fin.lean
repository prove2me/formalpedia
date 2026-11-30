-- Prove2me | Theorems.hex_bd.hex_7f.Thm_Matrix_singularValues_fin
-- name    : Matrix.singularValues_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:42:15.747656+00:00
-- url     : https://prove2.me/theorems/bd7f4979-5fd4-572a-9a3c-b9c016dd1352
-- title:
--   Matrix: singular Values fin
-- statement:
--   Singular values are square roots of the eigenvalues of `A†A`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L95-L98
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L95-L98

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.singularValues_fin (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    A.singularValues i =
      √(A.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace i) := by sorry
