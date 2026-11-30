-- Prove2me | Theorems.hex_d6.hex_b8.Thm_BN_mul_diagonal_mul_transpose_eq_sum_smul_vecMulVec
-- name    : BN.mul_diagonal_mul_transpose_eq_sum_smul_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:27:55.756777+00:00
-- url     : https://prove2.me/theorems/d6b88090-e318-525c-b611-41aeb0ae18d4
-- title:
--   BN: mul diagonal mul transpose eq sum smul vec Mul Vec
-- statement:
--   The BN construction uses the mul diagonal mul transpose eq sum smul vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L169-L176
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L169-L176

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}

theorem BN.mul_diagonal_mul_transpose_eq_sum_smul_vecMulVec
    [Fintype n] [DecidableEq n] (U : Matrix n n ℝ) (d : n → ℝ) :
    U * diagonal d * Uᵀ =
      ∑ k, d k • vecMulVec (U.col k) (U.col k) := by sorry
