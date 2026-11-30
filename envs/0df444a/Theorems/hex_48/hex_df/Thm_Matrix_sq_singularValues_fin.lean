-- Prove2me | Theorems.hex_48.hex_df.Thm_Matrix_sq_singularValues_fin
-- name    : Matrix.sq_singularValues_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:05:22.279851+00:00
-- url     : https://prove2.me/theorems/48df9ef2-1644-5a49-a2b8-e1d13ab43446
-- title:
--   Matrix: sq singular Values fin
-- statement:
--   On the first `dim(domain)` indices, singular values square to the eigenvalues of `A†A`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L108-L111
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L108-L111

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.sq_singularValues_fin (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    A.singularValues i ^ 2 =
      A.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace i := by sorry
