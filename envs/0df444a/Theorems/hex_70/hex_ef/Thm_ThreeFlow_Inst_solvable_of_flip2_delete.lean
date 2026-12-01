-- Prove2me | Theorems.hex_70.hex_ef.Thm_ThreeFlow_Inst_solvable_of_flip2_delete
-- name    : ThreeFlow.Inst.solvable_of_flip2_delete
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:36:10.532082+00:00
-- url     : https://prove2.me/theorems/70ef121c-0244-5a81-9ea8-7f41539980c5
-- title:
--   Inst: solvable of flip2 delete
-- statement:
--   **Reduction: reversing two root edges at `x` and deleting an edge leaving `x`.**
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L161-L221
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L161-L221

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}

theorem ThreeFlow.Inst.solvable_of_flip2_delete (ih : I.IH) (hI : I.Good) (hR : I.NoTight)
    (hd5 : I.d {I.z} ≤ 5) {x v : V} (hx : x ∈ I.W) (hv : v ∈ I.W) (hxv : x ≠ v)
    {e1 e2 q : E} (h12 : e1 ≠ e2) (he1 : Ends I.M e1 x I.z) (he2 : Ends I.M e2 x I.z)
    (hk1 : kappa I.M I.D x e1 = -1) (hk2 : kappa I.M I.D x e2 = -1) (hq : Ends I.M q x v)
    (hxacc : CutOK (I.d {x} - 1) (I.β x - 1)) (hvacc : CutOK (I.d {v} - 1) (I.β v - 1)) :
    I.Solvable := by sorry
