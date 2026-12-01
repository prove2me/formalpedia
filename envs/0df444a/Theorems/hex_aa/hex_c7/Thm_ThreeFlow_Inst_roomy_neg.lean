-- Prove2me | Theorems.hex_aa.hex_c7.Thm_ThreeFlow_Inst_roomy_neg
-- name    : ThreeFlow.Inst.roomy_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:46:37.140677+00:00
-- url     : https://prove2.me/theorems/aac77c65-e26e-5c31-a6a8-13fede81e2d8
-- title:
--   Inst: roomy neg
-- statement:
--   The Inst construction uses the roomy neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L180-L181
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L180-L181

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

theorem ThreeFlow.Inst.roomy_neg {d : ℕ} {b : ZMod 3} : Roomy d (-b) ↔ Roomy d b := by sorry
