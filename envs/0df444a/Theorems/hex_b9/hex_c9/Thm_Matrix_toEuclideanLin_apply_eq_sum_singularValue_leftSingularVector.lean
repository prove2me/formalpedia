-- Prove2me | Theorems.hex_b9.hex_c9.Thm_Matrix_toEuclideanLin_apply_eq_sum_singularValue_leftSingularVector
-- name    : Matrix.toEuclideanLin_apply_eq_sum_singularValue_leftSingularVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:03:43.451854+00:00
-- url     : https://prove2.me/theorems/b9c9d21b-f401-5786-975a-f933b84024db
-- title:
--   Matrix: to Euclidean Lin apply eq sum singular Value left Singular Vector
-- statement:
--   Operator-action form of the finite-dimensional SVD reconstruction: expanding `x` in the right
--   singular-vector orthonormal basis and applying `A` gives the sum of the singular-value weighted
--   left singular vectors.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L317-L337
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L317-L337

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.toEuclideanLin_apply_eq_sum_singularValue_leftSingularVector
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    A.toEuclideanLin x =
      ∑ i : Fin (Fintype.card n),
        A.rightSingularVectorBasis.repr x i •
          (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) := by sorry
