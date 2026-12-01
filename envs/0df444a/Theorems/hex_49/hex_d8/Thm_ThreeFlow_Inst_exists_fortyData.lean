-- Prove2me | Theorems.hex_49.hex_d8.Thm_ThreeFlow_Inst_exists_fortyData
-- name    : ThreeFlow.Inst.exists_fortyData
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:36.056701+00:00
-- url     : https://prove2.me/theorems/49d820a6-f42b-54d3-94bd-a58869db63f0
-- title:
--   Inst: exists forty Data
-- statement:
--   The Inst construction uses the exists forty Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L553-L601
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L553-L601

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

theorem ThreeFlow.Inst.exists_fortyData (hI : I.Good) (hdig : I.NoDigon) (hW2 : 2 ≤ I.W.card) {u : V}
    (hu : u ∈ I.W) (h4 : I.d {u} = 4) (hβ : I.β u = 0) :
    ∃ p1 q1 a1 b1 p2 q2 a2 b2, FortyData I u p1 q1 a1 b1 p2 q2 a2 b2 := by sorry
