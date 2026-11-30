-- Prove2me | Theorems.hex_4f.hex_6b.Thm_partial_homeo_source_connected_iff_target_connected
-- name    : partial_homeo_source_connected_iff_target_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:30:09.464118+00:00
-- url     : https://prove2.me/theorems/4f6bed4d-25a8-57e1-a932-31fe2b11d95a
-- title:
--   partial homeo source connected iff target connected: partial homeo source connected iff target connected
-- statement:
--   The partial homeo source connected iff target connected construction uses the partial homeo source connected iff target connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/PartialHomeomorphHelpers.lean#L21-L25
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/PartialHomeomorphHelpers.lean#L21-L25

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
set_option autoImplicit true

theorem partial_homeo_source_connected_iff_target_connected {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (h : OpenPartialHomeomorph X Y) : IsConnected h.source ↔ IsConnected h.target := by sorry
