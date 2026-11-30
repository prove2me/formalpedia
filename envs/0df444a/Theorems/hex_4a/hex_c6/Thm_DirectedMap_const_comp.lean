-- Prove2me | Theorems.hex_4a.hex_c6.Thm_DirectedMap_const_comp
-- name    : DirectedMap.const_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:14:57.038137+00:00
-- url     : https://prove2.me/theorems/4ac6e72a-ed79-5281-9c87-c88215e17195
-- title:
--   Directed Map: const comp
-- statement:
--   The Directed Map construction uses the const comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L102-L102
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L102-L102

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}

theorem DirectedMap.const_comp (c : γ) (f : D(α, β)) : (const β c).comp f = const α c := by sorry
