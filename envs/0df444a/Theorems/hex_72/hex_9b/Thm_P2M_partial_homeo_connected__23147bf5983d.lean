-- Prove2me | Theorems.hex_72.hex_9b.Thm_P2M_partial_homeo_connected__23147bf5983d
-- name    : P2M_partial_homeo_connected__23147bf5983d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:30:24.473427+00:00
-- url     : https://prove2.me/theorems/729b40b9-cf48-40db-8b19-7935283e777b
-- title:
--   P2 M partial homeo connected  23147bf5983d: P2 M partial homeo connected  23147bf5983d
-- statement:
--   The P2 M partial homeo connected  23147bf5983d construction uses the P2 M partial homeo connected  23147bf5983d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/PartialHomeomorphHelpers.lean#L10-L19
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/PartialHomeomorphHelpers.lean#L10-L19

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
set_option autoImplicit true

theorem P2M_partial_homeo_connected__23147bf5983d {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (h : OpenPartialHomeomorph X Y) (conn : IsConnected h.target) : (IsConnected h.source) := by sorry

alias «partial_homeo_connected'» := P2M_partial_homeo_connected__23147bf5983d
