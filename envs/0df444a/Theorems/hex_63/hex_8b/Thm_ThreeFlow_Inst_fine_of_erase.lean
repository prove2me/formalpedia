-- Prove2me | Theorems.hex_63.hex_8b.Thm_ThreeFlow_Inst_fine_of_erase
-- name    : ThreeFlow.Inst.fine_of_erase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:42:44.24513+00:00
-- url     : https://prove2.me/theorems/638bc42f-017e-5149-9c01-b8421e2e28fc
-- title:
--   Inst: fine of erase
-- statement:
--   The Inst construction uses the fine of erase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L127-L130
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L127-L130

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
include hR htype hx

theorem ThreeFlow.Inst.fine_of_erase {Y : Finset V} (hYW : Y ⊆ I.W.erase x) (hY : Y.Nonempty) :
    Fine (I.d Y) (I.bs Y) := by sorry
