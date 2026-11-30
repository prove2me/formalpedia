-- Prove2me | Theorems.hex_8d.hex_6c.Thm_BN_inner_add_left
-- name    : BN.inner_add_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:26:51.976081+00:00
-- url     : https://prove2.me/theorems/8d6c899c-4ee6-51d0-a0f0-be60fa4860c1
-- title:
--   BN: inner add left
-- statement:
--   The Frobenius pairing is additive in the first argument.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L44-L46
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L44-L46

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

theorem BN.inner_add_left (B₁ B₂ C : Matrix n n ℝ) :
    inner (B₁ + B₂) C = inner B₁ C + inner B₂ C := by sorry
