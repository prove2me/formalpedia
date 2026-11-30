-- Prove2me | Theorems.hex_61.hex_79.Thm_partial_homeo_connected
-- name    : partial_homeo_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:30:29.922889+00:00
-- url     : https://prove2.me/theorems/61790e82-a545-4c06-a8de-d6d0905a5b31
-- title:
--   partial homeo connected: partial homeo connected
-- statement:
--   The partial homeo connected construction uses the partial homeo connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/PartialHomeomorphHelpers.lean#L3-L8
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/PartialHomeomorphHelpers.lean#L3-L8

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
set_option autoImplicit true

theorem partial_homeo_connected {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (h : OpenPartialHomeomorph X Y) (conn : IsConnected h.source) : (IsConnected h.target) := by sorry
