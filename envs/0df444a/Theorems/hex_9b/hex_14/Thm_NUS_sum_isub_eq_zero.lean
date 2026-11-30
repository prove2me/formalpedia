-- Prove2me | Theorems.hex_9b.hex_14.Thm_NUS_sum_isub_eq_zero
-- name    : NUS.sum_isub_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:09:34.573454+00:00
-- url     : https://prove2.me/theorems/9b149542-ad74-4aad-bc3b-268cb933305d
-- title:
--   NUS: sum isub eq zero
-- statement:
--   The NUS construction uses the sum isub eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L104-L106
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L104-L106

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace

theorem NUS.sum_isub_eq_zero {α : Type*} [DecidableEq α] (T : Finset α) {a b : α}
    (ha : a ∈ T) (hb : b ∈ T) : ∑ k ∈ T, isub a b k = 0 := by sorry
