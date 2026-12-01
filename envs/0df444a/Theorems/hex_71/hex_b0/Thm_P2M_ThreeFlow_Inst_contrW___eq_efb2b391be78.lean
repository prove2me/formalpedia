-- Prove2me | Theorems.hex_71.hex_b0.Thm_P2M_ThreeFlow_Inst_contrW___eq_efb2b391be78
-- name    : P2M_ThreeFlow_Inst_contrW___eq_efb2b391be78
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:11:31.123497+00:00
-- url     : https://prove2.me/theorems/71b04509-a988-5864-8d24-6c10c9830329
-- title:
--   P2 M Three Flow Inst contr W   eq efb2b391be78: P2 M Three Flow Inst contr W   eq efb2b391be78
-- statement:
--   The P2 M Three Flow Inst contr W   eq efb2b391be78 construction uses the P2 M Three Flow Inst contr W   eq efb2b391be78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L189-L195
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L189-L195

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

theorem P2M_ThreeFlow_Inst_contrW___eq_efb2b391be78 (ha : a ∈ A) (v : V) : (I.contrW A a).β v =
    (if v = a then I.bs A else 0) + (if v ∈ A then 0 else I.β v) := by sorry

alias «ThreeFlow».«Inst».«contrW_β_eq» := P2M_ThreeFlow_Inst_contrW___eq_efb2b391be78
