-- Prove2me | Theorems.hex_b6.hex_75.Thm_ThreeFlow_Inst_cutOK_of_roomy_not60
-- name    : ThreeFlow.Inst.cutOK_of_roomy_not60
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:34:18.731811+00:00
-- url     : https://prove2.me/theorems/b675d425-f32a-5b1d-b1dd-c5af0d86dd51
-- title:
--   Inst: cut OK of roomy not60
-- statement:
--   The Inst construction uses the cut OK of roomy not60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L133-L138
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L133-L138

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

theorem ThreeFlow.Inst.cutOK_of_roomy_not60 {d : ℕ} {b : ZMod 3} (h : Roomy d b) (h' : ¬ (d = 6 ∧ b = 0)) :
    CutOK (d - 1) b := by sorry
