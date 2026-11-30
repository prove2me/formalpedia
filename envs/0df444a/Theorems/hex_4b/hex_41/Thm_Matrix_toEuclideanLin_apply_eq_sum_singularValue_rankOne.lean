-- Prove2me | Theorems.hex_4b.hex_41.Thm_Matrix_toEuclideanLin_apply_eq_sum_singularValue_rankOne
-- name    : Matrix.toEuclideanLin_apply_eq_sum_singularValue_rankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:05:44.616362+00:00
-- url     : https://prove2.me/theorems/4b41a147-9d56-524f-b800-e60426f09931
-- title:
--   Matrix: to Euclidean Lin apply eq sum singular Value rank One
-- statement:
--   Rank-one form of the SVD reconstruction after applying to a vector:
--   `A x = Σ i, s_i (u_i ⊗ v_i*) x`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L343-L359
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L343-L359

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.toEuclideanLin_apply_eq_sum_singularValue_rankOne
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    A.toEuclideanLin x =
      ∑ i : Fin (Fintype.card n),
        (((A.singularValues i : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (A.leftSingularVector i) (A.rightSingularVectorBasis i)) x := by sorry
