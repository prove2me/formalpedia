-- Prove2me | Theorems.hex_d6.hex_db.Thm_BN_CP_Pair_exists_split_of_le_sum
-- name    : BN.CP.Pair.exists_split_of_le_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:35.102149+00:00
-- url     : https://prove2.me/theorems/d6db0897-e7c8-5e29-bc8e-c62067a7566d
-- title:
--   Pair: exists split of le sum
-- statement:
--   Split a nonnegative `h` into summands bounded by a nonnegative family.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L134-L171
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L134-L171

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

theorem BN.CP.Pair.exists_split_of_le_sum {q : ℕ} (bound : Fin q → ℝ) (h : ℝ)
    (h0 : 0 ≤ h) (hb : ∀ a, 0 ≤ bound a) (hle : h ≤ ∑ a, bound a) :
    ∃ alloc : Fin q → ℝ,
      (∀ a, 0 ≤ alloc a) ∧ (∀ a, alloc a ≤ bound a) ∧ ∑ a, alloc a = h := by sorry

alias «BN».«exists_split_of_le_sum» := BN.CP.Pair.exists_split_of_le_sum
