-- Prove2me | Theorems.hex_da.hex_95.Thm_DirectedMap_coe_comp
-- name    : DirectedMap.coe_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:14:15.58394+00:00
-- url     : https://prove2.me/theorems/da9522a9-8ad1-5d1e-b2f4-a9ec947fc2a8
-- title:
--   Directed Map: coe comp
-- statement:
--   The Directed Map construction uses the coe comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L96-L96
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L96-L96

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}

theorem DirectedMap.coe_comp (f : D(β, γ)) (g : D(α, β)) : ⇑(f.comp g) = f ∘ g := by sorry

attribute [defeq] DirectedMap.coe_comp
