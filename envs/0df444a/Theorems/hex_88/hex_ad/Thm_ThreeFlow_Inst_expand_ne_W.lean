-- Prove2me | Theorems.hex_88.hex_ad.Thm_ThreeFlow_Inst_expand_ne_W
-- name    : ThreeFlow.Inst.expand_ne_W
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:11:47.525163+00:00
-- url     : https://prove2.me/theorems/88ad163e-ff2e-539f-8e92-dd7d0b9d77c3
-- title:
--   Inst: expand ne W
-- statement:
--   The Inst construction uses the expand ne W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L236-L251
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L236-L251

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

theorem ThreeFlow.Inst.expand_ne_W (ha : a ∈ A) (hAW : A ⊆ I.W) {B : Finset V} (hB : B ⊆ (I.contrW A a).W)
    (hne : B ≠ (I.contrW A a).W) : expand A a B ≠ I.W := by sorry
