-- Prove2me | Theorems.hex_c2.hex_03.Thm_ThreeFlow_contrM_cut
-- name    : ThreeFlow.contrM_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:11:30.448948+00:00
-- url     : https://prove2.me/theorems/c2031477-d611-5dc0-9e4b-16f41a56acda
-- title:
--   Three Flow: contr M cut
-- statement:
--   The Three Flow construction uses the contr M cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L104-L131
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L104-L131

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

theorem ThreeFlow.contrM_cut (ha : a ∈ A) {B : Finset V} (hB : ∀ v ∈ B, v ∈ A → v = a) :
    (contrM M A a).cut B = M.cut (expand A a B) := by sorry
