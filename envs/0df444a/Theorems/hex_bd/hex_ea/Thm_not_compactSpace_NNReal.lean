-- Prove2me | Theorems.hex_bd.hex_ea.Thm_not_compactSpace_NNReal
-- name    : not_compactSpace_NNReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:35:48.934534+00:00
-- url     : https://prove2.me/theorems/bdea7262-1c6c-5d0c-8299-7e1d9533973a
-- title:
--   not compact Space NNReal: not compact Space NNReal
-- statement:
--   `NNReal` (the nonnegative reals with the induced topology) is not a compact space.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Noncompact.lean#L54-L84
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Noncompact.lean#L54-L84

import Mathlib
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact
set_option autoImplicit true
open Set

theorem not_compactSpace_NNReal : ¬ CompactSpace NNReal := by sorry
