-- Prove2me | Theorems.hex_bb.hex_e6.Thm_ThreeFlow_Inst_contrRoot_W
-- name    : ThreeFlow.Inst.contrRoot_W
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:15:52.257931+00:00
-- url     : https://prove2.me/theorems/bbe6d32f-f337-5aeb-a3ae-984001bdac3f
-- title:
--   Inst: contr Root W
-- statement:
--   The Inst construction uses the contr Root W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L47-L49
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L47-L49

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

theorem ThreeFlow.Inst.contrRoot_W (hAW : A ⊆ I.W) : (I.contrRoot A g).W = A := by sorry
