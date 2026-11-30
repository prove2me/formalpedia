-- Prove2me | Theorems.hex_cb.hex_61.Thm_not_iic
-- name    : not_iic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:21:46.539988+00:00
-- url     : https://prove2.me/theorems/cb614bec-d972-4c4e-aeec-b9d38bfac6db
-- title:
--   not iic: not iic
-- statement:
--   The not iic construction uses the not iic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L33-L48
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L33-L48

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem not_iic (U : Set Real) (y : Real) (hu : IsOpen U) : (Iic y ≠ U) := by sorry
