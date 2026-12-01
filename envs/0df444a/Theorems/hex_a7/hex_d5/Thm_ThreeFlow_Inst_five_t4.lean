-- Prove2me | Theorems.hex_a7.hex_d5.Thm_ThreeFlow_Inst_five_t4
-- name    : ThreeFlow.Inst.five_t4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:43:20.843162+00:00
-- url     : https://prove2.me/theorems/a7d5167f-aad5-51dc-af69-4b02abaca2c9
-- title:
--   Inst: five t4
-- statement:
--   The Inst construction uses the five t4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L194-L210
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L194-L210

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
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
variable (hI : I.Good) (hR : I.NoTight)
  (htype : ∀ w ∈ I.W, (I.d {w} = 5 ∧ I.β w = 1) ∨ (I.d {w} = 6 ∧ I.β w = -1))
  {x : V} (hx : x ∈ I.W) (hdx : I.d {x} = 5) (hβx : I.β x = 1)
include hR htype hx hdx hβx

theorem ThreeFlow.Inst.five_t4 (hW' : I.d (I.W.erase x) = 8 ∧ I.bs (I.W.erase x) = 0) {B B' : Finset V}
    (hB : Dang I x B) (hB' : Dang I x B') (hZ : (B ∩ B').Nonempty)
    (ht : 4 ≤ ebtw I.M {x} (B ∪ B')) : False := by sorry
