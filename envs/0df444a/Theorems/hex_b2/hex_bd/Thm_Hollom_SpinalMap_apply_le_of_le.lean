-- Prove2me | Theorems.hex_b2.hex_bd.Thm_Hollom_SpinalMap_apply_le_of_le
-- name    : Hollom.SpinalMap.apply_le_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T10:10:32.920441+00:00
-- url     : https://prove2.me/theorems/b2bdf7ce-6516-4c83-8c08-103fc7e60068
-- title:
--   Spinal Map: apply le of le
-- statement:
--   The Spinal Map construction uses the apply le of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/b-mehta/AharoniKorman/blob/ea16ed47faa49d6d815c8fb397b02e71b231781b/AharoniKorman/Counterexample.lean#L502-L507
-- source:
--   https://github.com/b-mehta/AharoniKorman/blob/ea16ed47faa49d6d815c8fb397b02e71b231781b/AharoniKorman/Counterexample.lean#L502-L507

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Setoid.Partition
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.CompleteLattice
import Mathlib.Order.Interval.Set.Infinite
import Definitions.hex_98.hex_51.Def_AharoniKorman_ForMathlib_Misc
import Definitions.hex_2c.hex_e7.Def_AharoniKorman_Counterexample
set_option autoImplicit true
attribute [local aesop 2 simp] Set.subset_def Finset.subset_iff
open Hollom
local notation3 "h(" x ", " y ", " z ")" => toHollom (x, y, z)
variable {C : Set Hollom}
open Filter
variable {α : Type*} [PartialOrder α] {C : Set α}
open Hollom.SpinalMap
variable (f : SpinalMap C)
variable {x y z : α}

theorem Hollom.SpinalMap.apply_le_of_le (hC : IsChain (· ≤ ·) C) (hy : y ∈ C) (hx : x ≤ y) : f x ≤ y := by sorry
