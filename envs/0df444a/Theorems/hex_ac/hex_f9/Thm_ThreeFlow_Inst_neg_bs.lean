-- Prove2me | Theorems.hex_ac.hex_f9.Thm_ThreeFlow_Inst_neg_bs
-- name    : ThreeFlow.Inst.neg_bs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:46:19.050177+00:00
-- url     : https://prove2.me/theorems/acf905f5-2f03-5bd0-8d87-a653df596986
-- title:
--   Inst: neg bs
-- statement:
--   The Inst construction uses the neg bs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L166-L167
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L166-L167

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

theorem ThreeFlow.Inst.neg_bs (I : Inst V E) (A : Finset V) : I.neg.bs A = -I.bs A := by sorry
