-- Prove2me | Theorems.hex_d7.hex_b8.Thm_ico_not_open
-- name    : ico_not_open
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:22:01.010673+00:00
-- url     : https://prove2.me/theorems/d7b8ee8f-9681-4fe4-9501-7586436cb1d1
-- title:
--   ico not open: ico not open
-- statement:
--   The ico not open construction uses the ico not open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L87-L132
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L87-L132

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem ico_not_open (x y  : Real) (hxy : x < y) : ¬ IsOpen (Ico x y) := by sorry
