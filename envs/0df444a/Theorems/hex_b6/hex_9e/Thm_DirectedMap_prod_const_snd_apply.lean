-- Prove2me | Theorems.hex_b6.hex_9e.Thm_DirectedMap_prod_const_snd_apply
-- name    : DirectedMap.prod_const_snd_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:18:20.73233+00:00
-- url     : https://prove2.me/theorems/b69edaef-3691-5766-8492-990ab14d59fd
-- title:
--   Directed Map: prod const snd apply
-- statement:
--   The Directed Map construction uses the prod const snd apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/constructions.lean#L148-L149
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/constructions.lean#L148-L149

import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
import Definitions.hex_60.hex_38.Def_Lean4_monotone_path
import Definitions.hex_ee.hex_0f.Def_Lean4_constructions
set_option autoImplicit true
open DirectedMap
open scoped unitInterval
universe u v
variable {α β γ δ : Type*}  [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]

theorem DirectedMap.prod_const_snd_apply (F : D(α × β, γ)) (b : β) (a : α) :
  DirectedMap.prod_const_snd F b a = F (a, b) := by sorry

attribute [defeq] DirectedMap.prod_const_snd_apply
