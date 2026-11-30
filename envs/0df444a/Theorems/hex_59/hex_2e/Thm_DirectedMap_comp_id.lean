-- Prove2me | Theorems.hex_59.hex_2e.Thm_DirectedMap_comp_id
-- name    : DirectedMap.comp_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:14:56.608357+00:00
-- url     : https://prove2.me/theorems/592e284b-3de2-50db-b461-ef3d32eeec51
-- title:
--   Directed Map: comp id
-- statement:
--   The Directed Map construction uses the comp id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L101-L101
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L101-L101

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}

theorem DirectedMap.comp_id (f : D(α, β)) : f.comp (DirectedMap.id α) = f := by sorry
