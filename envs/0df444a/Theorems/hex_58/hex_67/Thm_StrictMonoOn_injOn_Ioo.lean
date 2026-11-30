-- Prove2me | Theorems.hex_58.hex_67.Thm_StrictMonoOn_injOn_Ioo
-- name    : StrictMonoOn.injOn_Ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:25:54.176265+00:00
-- url     : https://prove2.me/theorems/5867f3d8-048c-5d5d-9f17-680436f3b2a5
-- title:
--   Strict Mono On: inj On Ioo
-- statement:
--   The Strict Mono On construction uses the inj On Ioo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L439-L461
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L439-L461

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem StrictMonoOn.injOn_Ioo {α : Type u_1} {β : Type u_2} {f : α → β}
  [LinearOrder α] [LinearOrder β] {a : α} {b : α} (h : StrictMonoOn f (Set.Icc a b)) :
  InjOn f (Set.Ioo a b) := by sorry
