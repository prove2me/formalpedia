-- Prove2me | Theorems.hex_88.hex_70.Thm_DirectedMap_prod_const_fst_apply
-- name    : DirectedMap.prod_const_fst_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:18:20.114173+00:00
-- url     : https://prove2.me/theorems/887082e4-ec43-5346-8b6d-d91109c89b7d
-- title:
--   Directed Map: prod const fst apply
-- statement:
--   The Directed Map construction uses the prod const fst apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/constructions.lean#L138-L139
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/constructions.lean#L138-L139

import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
import Definitions.hex_60.hex_38.Def_Lean4_monotone_path
import Definitions.hex_ee.hex_0f.Def_Lean4_constructions
set_option autoImplicit true
open DirectedMap
open scoped unitInterval
universe u v
variable {α β γ δ : Type*}  [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]

theorem DirectedMap.prod_const_fst_apply (F : D(α × β, γ)) (a : α) (b : β) :
  DirectedMap.prod_const_fst F a b = F (a, b) := by sorry

attribute [defeq] DirectedMap.prod_const_fst_apply
