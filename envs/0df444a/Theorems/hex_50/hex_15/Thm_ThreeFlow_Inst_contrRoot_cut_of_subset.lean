-- Prove2me | Theorems.hex_50.hex_15.Thm_ThreeFlow_Inst_contrRoot_cut_of_subset
-- name    : ThreeFlow.Inst.contrRoot_cut_of_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:15:53.739842+00:00
-- url     : https://prove2.me/theorems/50151e61-3c3c-556e-8cce-ac80b9a8671b
-- title:
--   Inst: contr Root cut of subset
-- statement:
--   The Inst construction uses the contr Root cut of subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L53-L60
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L53-L60

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {g : E → ZMod 3}

theorem ThreeFlow.Inst.contrRoot_cut_of_subset (hI : I.Pre) (hAW : A ⊆ I.W) {B : Finset V} (hB : B ⊆ A) :
    (I.contrRoot A g).M.cut B = I.M.cut B := by sorry
