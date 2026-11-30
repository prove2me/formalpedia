-- Prove2me | Theorems.hex_c9.hex_f7.Thm_DirectedMap_coe_injective
-- name    : DirectedMap.coe_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:14:58.599071+00:00
-- url     : https://prove2.me/theorems/c9f7ed7a-a654-5bbc-8e40-47dd6c265d7b
-- title:
--   Directed Map: coe injective
-- statement:
--   The Directed Map construction uses the coe injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L105-L106
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L105-L106

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}

theorem DirectedMap.coe_injective : @Function.Injective D(α, β) (α → β) (↑) := by sorry
