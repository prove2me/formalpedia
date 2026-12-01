-- Prove2me | Theorems.hex_c4.hex_52.Thm_ThreeFlow_Inst_six_choice
-- name    : ThreeFlow.Inst.six_choice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:39:27.138673+00:00
-- url     : https://prove2.me/theorems/c4527a0e-94a5-5903-b4cc-02a2f16d73e9
-- title:
--   Inst: six choice
-- statement:
--   Some neighbour `v` of `x` lies in every set containing `x` with `d = 6` and boundary `0`.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSix.lean#L149-L268
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSix.lean#L149-L268

module
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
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
variable (hI : I.Good) (hR : I.NoTight) (hdig : I.NoDigon) {x : V} (hx : x ∈ I.W)
  (hdx : I.d {x} = 6) (hβx : I.β x = -1) (hN : (wEdges I x).card = 5)
include hI hR hdig hx hdx hβx hN

theorem ThreeFlow.Inst.six_choice (hdW : I.d I.W = 5) (hbW : I.bs I.W = 1) :
    ∃ q ∈ wEdges I x, ∀ A ⊆ I.W, x ∈ A → other I.M x q ∉ A → 2 ≤ A.card → A ≠ I.W →
      ¬ (I.d A = 6 ∧ I.bs A = 0) := by sorry
