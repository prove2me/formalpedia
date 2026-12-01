-- Prove2me | Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
-- name    : ThreeFlow.Inst.contrW_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:11:14.495981+00:00
-- url     : https://prove2.me/theorems/cba40b8a-6733-5d9f-8ba9-41881a2f14e9
-- title:
--   Inst: contr W z
-- statement:
--   The Inst construction uses the contr W z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L187-L187
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L187-L187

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

theorem ThreeFlow.Inst.contrW_z : (I.contrW A a).z = I.z := by sorry

attribute [defeq] ThreeFlow.Inst.contrW_z
