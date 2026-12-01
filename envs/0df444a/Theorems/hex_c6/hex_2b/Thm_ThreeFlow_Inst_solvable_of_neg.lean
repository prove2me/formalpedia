-- Prove2me | Theorems.hex_c6.hex_2b.Thm_ThreeFlow_Inst_solvable_of_neg
-- name    : ThreeFlow.Inst.solvable_of_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:47:02.513598+00:00
-- url     : https://prove2.me/theorems/c62b62e6-f2e8-5915-8bdc-895e97d2835f
-- title:
--   Inst: solvable of neg
-- statement:
--   The Inst construction uses the solvable of neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L201-L209
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L201-L209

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

theorem ThreeFlow.Inst.solvable_of_neg (h : I.neg.Solvable) : I.Solvable := by sorry
