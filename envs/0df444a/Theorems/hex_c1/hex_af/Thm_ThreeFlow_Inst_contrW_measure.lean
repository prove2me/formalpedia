-- Prove2me | Theorems.hex_c1.hex_af.Thm_ThreeFlow_Inst_contrW_measure
-- name    : ThreeFlow.Inst.contrW_measure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:12:23.794437+00:00
-- url     : https://prove2.me/theorems/c1af0dac-32dc-52cf-a8a3-ef3ed248aa80
-- title:
--   Inst: contr W measure
-- statement:
--   The Inst construction uses the contr W measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L347-L361
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L347-L361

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

theorem ThreeFlow.Inst.contrW_measure (hI : I.Good) (ha : a ∈ A) (hAW : A ⊆ I.W) (h2 : 2 ≤ A.card) :
    (I.contrW A a).measure < I.measure := by sorry
