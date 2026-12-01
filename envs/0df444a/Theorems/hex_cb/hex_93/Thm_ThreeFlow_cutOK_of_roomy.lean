-- Prove2me | Theorems.hex_cb.hex_93.Thm_ThreeFlow_cutOK_of_roomy
-- name    : ThreeFlow.cutOK_of_roomy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:01:02.860877+00:00
-- url     : https://prove2.me/theorems/cb934d9e-49d4-5e3b-af70-312c4a30d9e0
-- title:
--   Three Flow: cut OK of roomy
-- statement:
--   The Three Flow construction uses the cut OK of roomy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L144-L145
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L144-L145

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

theorem ThreeFlow.cutOK_of_roomy {d : ℕ} {b : ZMod 3} (h : Roomy d b) (b' : ZMod 3) : CutOK d b' := by sorry
