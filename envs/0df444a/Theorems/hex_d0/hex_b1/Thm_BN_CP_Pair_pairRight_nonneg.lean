-- Prove2me | Theorems.hex_d0.hex_b1.Thm_BN_CP_Pair_pairRight_nonneg
-- name    : BN.CP.Pair.pairRight_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:27.667132+00:00
-- url     : https://prove2.me/theorems/d0b1fd65-5d29-56f4-921c-bcb14a811395
-- title:
--   Pair: pair Right nonneg
-- statement:
--   The Pair construction uses the pair Right nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L43-L49
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L43-L49

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

theorem BN.CP.Pair.pairRight_nonneg {p : n → ℝ} (hp : 0 ≤ p) (i j : n) : 0 ≤ pairRight p i j := by sorry

alias «BN».«pairRight_nonneg» := BN.CP.Pair.pairRight_nonneg
