-- Prove2me | Theorems.hex_6f.hex_76.Thm_Matrix_conjTranspose_mul_self_eq_sum_sq_singularValue_vecMulVec
-- name    : Matrix.conjTranspose_mul_self_eq_sum_sq_singularValue_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:43:12.398806+00:00
-- url     : https://prove2.me/theorems/6f76d5d4-a54a-582b-a524-8a797fffb90f
-- title:
--   Matrix: conj Transpose mul self eq sum sq singular Value vec Mul Vec
-- statement:
--   Literal matrix form of HDP Remark 4.1.4 for the right Gram matrix:
--   `Aᴴ * A = Σ i, s_i^2 • vecMulVec v_i (star v_i)`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L477-L491
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L477-L491

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.conjTranspose_mul_self_eq_sum_sq_singularValue_vecMulVec [DecidableEq m]
    (A : Matrix m n 𝕜) :
    Aᴴ * A =
      ∑ i : Fin (Fintype.card n),
        ((A.singularValues i ^ 2 : ℝ) : 𝕜) •
          Matrix.vecMulVec (A.rightSingularVectorBasis i) (star (A.rightSingularVectorBasis i)) := by sorry
