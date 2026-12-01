-- Prove2me | Theorems.hex_b2.hex_26.Thm_ThreeFlow_Inst_acc_cases
-- name    : ThreeFlow.Inst.acc_cases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:46:57.186069+00:00
-- url     : https://prove2.me/theorems/b226dfe0-9ee5-5ed7-9016-400087343e5e
-- title:
--   Inst: acc cases
-- statement:
--   The Inst construction uses the acc cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L230-L237
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L230-L237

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

theorem ThreeFlow.Inst.acc_cases {d : ℕ} {b : ZMod 3} (h : CutOK d b) (h40 : ¬ (d = 4 ∧ b = 0)) :
    (CutOK (d - 1) (b - 1) ∧ CutOK (d - 1) (b - -1)) ∨
      (TypeP d b ∧ CutOK (d - 1) (b - 1) ∧ ¬ CutOK (d - 1) (b - -1)) ∨
      (TypeN d b ∧ CutOK (d - 1) (b - -1) ∧ ¬ CutOK (d - 1) (b - 1)) := by sorry
