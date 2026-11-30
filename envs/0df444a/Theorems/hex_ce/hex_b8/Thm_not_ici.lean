-- Prove2me | Theorems.hex_ce.hex_b8.Thm_not_ici
-- name    : not_ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:21:25.821535+00:00
-- url     : https://prove2.me/theorems/ceb8300a-b11c-4cc8-a30d-79063e441664
-- title:
--   not ici: not ici
-- statement:
--   The not ici construction uses the not ici property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L16-L31
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L16-L31

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem not_ici (U : Set Real) (y : Real) (hu : IsOpen U) : (Ici y ≠ U) := by sorry
