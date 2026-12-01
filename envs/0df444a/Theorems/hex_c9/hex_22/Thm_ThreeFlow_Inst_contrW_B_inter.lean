-- Prove2me | Theorems.hex_c9.hex_22.Thm_ThreeFlow_Inst_contrW_B_inter
-- name    : ThreeFlow.Inst.contrW_B_inter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:11:31.686151+00:00
-- url     : https://prove2.me/theorems/c922f057-e5ea-51e8-9475-10f50bedcefd
-- title:
--   Inst: contr W B inter
-- statement:
--   The Inst construction uses the contr W B inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L209-L214
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L209-L214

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
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {a : V}

theorem ThreeFlow.Inst.contrW_B_inter (ha : a ∈ A) (hAW : A ⊆ I.W) {B : Finset V} (hB : B ⊆ (I.contrW A a).W) :
    ∀ v ∈ B, v ∈ A → v = a := by sorry
