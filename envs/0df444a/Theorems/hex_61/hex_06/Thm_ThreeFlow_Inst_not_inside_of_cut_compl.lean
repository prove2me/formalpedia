-- Prove2me | Theorems.hex_61.hex_06.Thm_ThreeFlow_Inst_not_inside_of_cut_compl
-- name    : ThreeFlow.Inst.not_inside_of_cut_compl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:16:01.723166+00:00
-- url     : https://prove2.me/theorems/6106389c-0d35-50cd-b6e5-da10236c329f
-- title:
--   Inst: not inside of cut compl
-- statement:
--   The Inst construction uses the not inside of cut compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L83-L88
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L83-L88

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

theorem ThreeFlow.Inst.not_inside_of_cut_compl {e : E} (he : e ∈ I.M.cut (I.S \ A)) : ¬ Inside I.M A e := by sorry
