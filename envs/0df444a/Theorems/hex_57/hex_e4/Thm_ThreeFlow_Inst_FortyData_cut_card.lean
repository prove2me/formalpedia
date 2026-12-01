-- Prove2me | Theorems.hex_57.hex_e4.Thm_ThreeFlow_Inst_FortyData_cut_card
-- name    : ThreeFlow.Inst.FortyData.cut_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:02.954208+00:00
-- url     : https://prove2.me/theorems/57e4b3d9-49c8-58e6-b9ce-48d5f4a15107
-- title:
--   Forty Data: cut card
-- statement:
--   The Forty Data construction uses the cut card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L183-L189
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L183-L189

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_6f.hex_ae.Thm_ThreeFlow_PairData_cut_card

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {u a1 b1 a2 b2 : V} {p1 q1 p2 q2 : E}
open ThreeFlow.Inst.FortyData
variable (hF : FortyData I u p1 q1 a1 b1 p2 q2 a2 b2)
include hF

theorem ThreeFlow.Inst.FortyData.cut_card {B : Finset V} (huB : u ∉ B) :
    (I.forty u p1 q1 b1 p2 q2 b2).d B + (if a2 ∈ B ∧ b2 ∈ B then 2 else 0) +
      (if a1 ∈ B ∧ b1 ∈ B then 2 else 0) = I.d B := by sorry
