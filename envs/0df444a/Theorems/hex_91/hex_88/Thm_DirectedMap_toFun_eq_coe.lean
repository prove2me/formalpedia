-- Prove2me | Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
-- name    : DirectedMap.toFun_eq_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:14:15.704232+00:00
-- url     : https://prove2.me/theorems/9188862f-6a87-5e3d-a475-6385746e99e3
-- title:
--   Directed Map: to Fun eq coe
-- statement:
--   The Directed Map construction uses the to Fun eq coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L64-L64
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L64-L64

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap

theorem DirectedMap.toFun_eq_coe {f : D(α, β)} : f.toFun = (f : α → β) := by sorry

attribute [defeq] DirectedMap.toFun_eq_coe
