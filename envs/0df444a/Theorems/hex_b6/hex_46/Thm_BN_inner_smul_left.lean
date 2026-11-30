-- Prove2me | Theorems.hex_b6.hex_46.Thm_BN_inner_smul_left
-- name    : BN.inner_smul_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:24:24.508052+00:00
-- url     : https://prove2.me/theorems/b646aa6a-21a9-5eac-a72c-b2191c0b261d
-- title:
--   BN: inner smul left
-- statement:
--   The Frobenius pairing is homogeneous in the first argument.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L54-L56
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L54-L56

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

theorem BN.inner_smul_left (r : ℝ) (B C : Matrix n n ℝ) :
    inner (r • B) C = r * inner B C := by sorry
