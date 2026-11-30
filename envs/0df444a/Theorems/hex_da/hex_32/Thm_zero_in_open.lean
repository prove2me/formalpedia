-- Prove2me | Theorems.hex_da.hex_32.Thm_zero_in_open
-- name    : zero_in_open
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:23:42.084555+00:00
-- url     : https://prove2.me/theorems/da320be0-af2d-51b6-82da-7675c0e6b46c
-- title:
--   zero in open: zero in open
-- statement:
--   The zero in open construction uses the zero in open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L902-L945
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L902-L945

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem zero_in_open (a b : NNReal) (h : IsOpen ((Ioo a b) ∪ {0})) : a ≤ 0 ∧ 0 < b := by sorry
