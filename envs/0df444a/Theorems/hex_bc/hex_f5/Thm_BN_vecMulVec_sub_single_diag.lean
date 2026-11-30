-- Prove2me | Theorems.hex_bc.hex_f5.Thm_BN_vecMulVec_sub_single_diag
-- name    : BN.vecMulVec_sub_single_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:21:04.231791+00:00
-- url     : https://prove2.me/theorems/bcf5a439-2971-53d4-be3a-5894ffbb3e0a
-- title:
--   BN: vec Mul Vec sub single diag
-- statement:
--   The BN construction uses the vec Mul Vec sub single diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L257-L265
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L257-L265

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}

theorem BN.vecMulVec_sub_single_diag {n : Type*} [DecidableEq n] (u v a : n) :
    vecMulVec (e u - e v) (e u - e v) a a =
      if u = v then (0 : ℝ) else if a = u ∨ a = v then 1 else 0 := by sorry
