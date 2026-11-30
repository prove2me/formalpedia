-- Prove2me | Theorems.hex_d1.hex_19.Thm_BN_inner_add_right
-- name    : BN.inner_add_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:36:06.487925+00:00
-- url     : https://prove2.me/theorems/d119524f-98f9-5b83-905c-0b040a08555e
-- title:
--   BN: inner add right
-- statement:
--   The Frobenius pairing is additive in the second argument.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L49-L51
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L49-L51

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
variable [Fintype n]

theorem BN.inner_add_right (B C₁ C₂ : Matrix n n ℝ) :
    inner B (C₁ + C₂) = inner B C₁ + inner B C₂ := by sorry
