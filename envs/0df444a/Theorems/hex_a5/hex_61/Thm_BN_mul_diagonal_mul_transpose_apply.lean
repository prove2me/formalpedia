-- Prove2me | Theorems.hex_a5.hex_61.Thm_BN_mul_diagonal_mul_transpose_apply
-- name    : BN.mul_diagonal_mul_transpose_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:18.420832+00:00
-- url     : https://prove2.me/theorems/a561542c-54dc-5c80-b6e8-cec098d74f4b
-- title:
--   BN: mul diagonal mul transpose apply
-- statement:
--   The BN construction uses the mul diagonal mul transpose apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L160-L167
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L160-L167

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

theorem BN.mul_diagonal_mul_transpose_apply [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (d : n → ℝ) (a b : n) :
    (U * diagonal d * Uᵀ) a b = ∑ k, d k * U a k * U b k := by sorry
