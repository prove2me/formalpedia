-- Prove2me | Theorems.hex_5b.hex_29.Thm_BN_inner_vecMulVec_sub_single
-- name    : BN.inner_vecMulVec_sub_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:05.794167+00:00
-- url     : https://prove2.me/theorems/5b29319c-f01b-5d9f-a45f-019f68a57a3f
-- title:
--   BN: inner vec Mul Vec sub single
-- statement:
--   The BN construction uses the inner vec Mul Vec sub single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L123-L156
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L123-L156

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

theorem BN.inner_vecMulVec_sub_single [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) {i j : n} (hij : i ≠ j) :
    inner C (vecMulVec (e i - e j) (e i - e j)) =
      C i i + C j j - 2 * C i j := by sorry
