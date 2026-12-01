-- Prove2me | Theorems.hex_b2.hex_6d.Thm_ThreeFlow_cutOK_iff
-- name    : ThreeFlow.cutOK_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:00:51.223078+00:00
-- url     : https://prove2.me/theorems/b26dc968-002f-58bd-9e24-8e5ef0da70c5
-- title:
--   Three Flow: cut OK iff
-- statement:
--   The Three Flow construction uses the cut OK iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L107-L108
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L107-L108

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow

theorem ThreeFlow.cutOK_iff (d : ℕ) (b : ZMod 3) : CutOK d b ↔ 6 ≤ d ∨ (d = 5 ∧ b ≠ 0) ∨ (d = 4 ∧ b = 0) := by sorry
