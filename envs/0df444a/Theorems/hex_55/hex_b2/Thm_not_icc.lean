-- Prove2me | Theorems.hex_55.hex_b2.Thm_not_icc
-- name    : not_icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:23:17.325822+00:00
-- url     : https://prove2.me/theorems/55b2d560-f00d-5824-ad9e-56d1c2415679
-- title:
--   not icc: not icc
-- statement:
--   The not icc construction uses the not icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L178-L205
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L178-L205

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem not_icc (U : Set Real) (x y : Real) (hu : IsOpen U) (h : Icc x y = U) : (U = ∅) := by sorry
