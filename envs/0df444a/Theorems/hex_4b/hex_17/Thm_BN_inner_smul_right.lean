-- Prove2me | Theorems.hex_4b.hex_17.Thm_BN_inner_smul_right
-- name    : BN.inner_smul_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:36:31.527058+00:00
-- url     : https://prove2.me/theorems/4b17293b-1131-5c2d-817b-b1ac0c9f3aeb
-- title:
--   BN: inner smul right
-- statement:
--   The Frobenius pairing is homogeneous in the second argument.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L59-L61
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L59-L61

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

theorem BN.inner_smul_right (r : ℝ) (B C : Matrix n n ℝ) :
    inner B (r • C) = r * inner B C := by sorry
