-- Prove2me | Theorems.hex_da.hex_f1.Thm_ThreeFlow_Inst_deficient_neg
-- name    : ThreeFlow.Inst.deficient_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:46:51.081654+00:00
-- url     : https://prove2.me/theorems/daf1b167-4acf-58b1-babc-c213205ca7e3
-- title:
--   Inst: deficient neg
-- statement:
--   The Inst construction uses the deficient neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L183-L184
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L183-L184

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

theorem ThreeFlow.Inst.deficient_neg {d : ℕ} {b : ZMod 3} : Deficient d (-b) ↔ Deficient d b := by sorry
