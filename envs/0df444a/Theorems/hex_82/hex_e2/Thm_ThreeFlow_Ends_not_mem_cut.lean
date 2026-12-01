-- Prove2me | Theorems.hex_82.hex_e2.Thm_ThreeFlow_Ends_not_mem_cut
-- name    : ThreeFlow.Ends.not_mem_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:29:32.605896+00:00
-- url     : https://prove2.me/theorems/82e292f6-219d-5a8e-bb41-4e0c7e0f13f5
-- title:
--   Ends: not mem cut
-- statement:
--   The Ends construction uses the not mem cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L47-L50
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L47-L50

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
variable {M : MG V E} {e : E} {a b x y : V}

theorem ThreeFlow.Ends.not_mem_cut (h : Ends M e a b) {v : V} (hva : v ≠ a) (hvb : v ≠ b) :
    e ∉ M.cut {v} := by sorry
