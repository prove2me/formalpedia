-- Prove2me | Theorems.hex_5c.hex_12.Thm_ThreeFlow_Inst_contrW_good
-- name    : ThreeFlow.Inst.contrW_good
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:12:23.253153+00:00
-- url     : https://prove2.me/theorems/5c125ab0-a983-5d94-9d5e-7e1f4ea0a948
-- title:
--   Inst: contr W good
-- statement:
--   The Inst construction uses the contr W good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L300-L345
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L300-L345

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

theorem ThreeFlow.Inst.contrW_good (hI : I.Good) (ha : a ∈ A) (hAW : A ⊆ I.W) : (I.contrW A a).Good := by sorry
