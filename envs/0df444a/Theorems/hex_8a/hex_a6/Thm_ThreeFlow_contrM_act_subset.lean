-- Prove2me | Theorems.hex_8a.hex_a6.Thm_ThreeFlow_contrM_act_subset
-- name    : ThreeFlow.contrM_act_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:11:41.826912+00:00
-- url     : https://prove2.me/theorems/8aa69f23-9361-5d4a-baf3-ecc710debeaa
-- title:
--   Three Flow: contr M act subset
-- statement:
--   The Three Flow construction uses the contr M act subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L133-L133
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L133-L133

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable (M : MG V E) {A : Finset V} {a : V}

theorem ThreeFlow.contrM_act_subset : (contrM M A a).act ⊆ M.act := by sorry
