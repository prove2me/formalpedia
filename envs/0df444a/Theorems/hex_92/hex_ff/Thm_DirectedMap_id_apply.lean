-- Prove2me | Theorems.hex_92.hex_ff.Thm_DirectedMap_id_apply
-- name    : DirectedMap.id_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:14:15.508135+00:00
-- url     : https://prove2.me/theorems/92ffdcbf-7892-59d6-ad9b-cf021aed5755
-- title:
--   Directed Map: id apply
-- statement:
--   The Directed Map construction uses the id apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L94-L94
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L94-L94

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}

theorem DirectedMap.id_apply (a : α) : DirectedMap.id α a = a := by sorry

attribute [defeq] DirectedMap.id_apply
