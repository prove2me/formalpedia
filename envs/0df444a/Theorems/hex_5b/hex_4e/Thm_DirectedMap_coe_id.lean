-- Prove2me | Theorems.hex_5b.hex_4e.Thm_DirectedMap_coe_id
-- name    : DirectedMap.coe_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:14:15.579297+00:00
-- url     : https://prove2.me/theorems/5b4ebc54-338e-579b-9272-bf69ee01bf08
-- title:
--   Directed Map: coe id
-- statement:
--   The Directed Map construction uses the coe id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L77-L77
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L77-L77

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)

theorem DirectedMap.coe_id : ⇑(DirectedMap.id α) = id := by sorry

attribute [defeq] DirectedMap.coe_id
