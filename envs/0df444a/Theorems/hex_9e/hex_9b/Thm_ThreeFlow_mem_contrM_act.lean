-- Prove2me | Theorems.hex_9e.hex_9b.Thm_ThreeFlow_mem_contrM_act
-- name    : ThreeFlow.mem_contrM_act
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:11:14.562412+00:00
-- url     : https://prove2.me/theorems/9e9b3e8e-dd03-54aa-ae0b-30f4ed89f177
-- title:
--   Three Flow: mem contr M act
-- statement:
--   The Three Flow construction uses the mem contr M act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L44-L45
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L44-L45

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

theorem ThreeFlow.mem_contrM_act {e : E} : e ∈ (contrM M A a).act ↔ e ∈ M.act ∧ ¬ Inside M A e := by sorry
