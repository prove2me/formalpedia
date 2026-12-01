-- Prove2me | Theorems.hex_9f.hex_d4.Thm_ThreeFlow_Inst_neg_good
-- name    : ThreeFlow.Inst.neg_good
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:47:02.55718+00:00
-- url     : https://prove2.me/theorems/9fd46e4f-6366-56ed-be4a-9821b74c652a
-- title:
--   Inst: neg good
-- statement:
--   The Inst construction uses the neg good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L186-L199
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L186-L199

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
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

theorem ThreeFlow.Inst.neg_good (hI : I.Good) : I.neg.Good := by sorry
