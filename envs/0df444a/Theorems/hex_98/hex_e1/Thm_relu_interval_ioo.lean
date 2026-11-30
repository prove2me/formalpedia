-- Prove2me | Theorems.hex_98.hex_e1.Thm_relu_interval_ioo
-- name    : relu_interval_ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:23:25.975783+00:00
-- url     : https://prove2.me/theorems/98e1e37b-840a-5aad-be43-5ef51fc4b69b
-- title:
--   relu interval ioo: relu interval ioo
-- statement:
--   The relu interval ioo construction uses the relu interval ioo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L380-L437
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L380-L437

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem relu_interval_ioo {U : Set NNReal} {a b : Real} (h : Ioo a b = relu ⁻¹' U) :
  (relu '' (Set.Ioo a b) = U) := by sorry
