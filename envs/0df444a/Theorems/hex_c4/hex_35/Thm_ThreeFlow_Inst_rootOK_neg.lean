-- Prove2me | Theorems.hex_c4.hex_35.Thm_ThreeFlow_Inst_rootOK_neg
-- name    : ThreeFlow.Inst.rootOK_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:46:45.835158+00:00
-- url     : https://prove2.me/theorems/c435f213-4b8e-502f-930e-dc4ccb82b49d
-- title:
--   Inst: root OK neg
-- statement:
--   The Inst construction uses the root OK neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L174-L175
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L174-L175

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

theorem ThreeFlow.Inst.rootOK_neg {d : ℕ} {b : ZMod 3} : RootOK d (-b) ↔ RootOK d b := by sorry
