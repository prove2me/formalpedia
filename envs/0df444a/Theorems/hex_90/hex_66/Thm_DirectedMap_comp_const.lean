-- Prove2me | Theorems.hex_90.hex_66.Thm_DirectedMap_comp_const
-- name    : DirectedMap.comp_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:14:57.767702+00:00
-- url     : https://prove2.me/theorems/90663dca-a300-506c-ad2f-7ddaa39659c8
-- title:
--   Directed Map: comp const
-- statement:
--   The Directed Map construction uses the comp const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L103-L103
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L103-L103

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}

theorem DirectedMap.comp_const (f : D(β, γ)) (b : β) : f.comp (const α b) = const α (f b) := by sorry
