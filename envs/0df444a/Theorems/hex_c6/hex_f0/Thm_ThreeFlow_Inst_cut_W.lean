-- Prove2me | Theorems.hex_c6.hex_f0.Thm_ThreeFlow_Inst_cut_W
-- name    : ThreeFlow.Inst.cut_W
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:20.607059+00:00
-- url     : https://prove2.me/theorems/c6f0c4b1-96c9-5be3-8cc7-3c3bf6005d26
-- title:
--   Inst: cut W
-- statement:
--   The Inst construction uses the cut W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L452-L453
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L452-L453

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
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

theorem ThreeFlow.Inst.cut_W (hI : I.Good) : I.M.cut I.W = I.M.cut {I.z} := by sorry
