-- Prove2me | Theorems.hex_85.hex_6c.Thm_P2M_ThreeFlow_Inst_five_W__7214e7e3c1fa
-- name    : P2M_ThreeFlow_Inst_five_W__7214e7e3c1fa
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:43:07.344861+00:00
-- url     : https://prove2.me/theorems/856c17d4-2c78-5436-ba75-0608fb47b11e
-- title:
--   P2 M Three Flow Inst five W  7214e7e3c1fa: P2 M Three Flow Inst five W  7214e7e3c1fa
-- statement:
--   The P2 M Three Flow Inst five W  7214e7e3c1fa construction uses the P2 M Three Flow Inst five W  7214e7e3c1fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L169-L191
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L169-L191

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
include hI hx hdx hβx

theorem P2M_ThreeFlow_Inst_five_W__7214e7e3c1fa (hN : (wEdges I x).card = 4) (hdW : I.d I.W = 5) (hbW : I.bs I.W = 1) :
    I.d (I.W.erase x) = 8 ∧ I.bs (I.W.erase x) = 0 := by sorry

alias «ThreeFlow».«Inst».«five_W'» := P2M_ThreeFlow_Inst_five_W__7214e7e3c1fa
