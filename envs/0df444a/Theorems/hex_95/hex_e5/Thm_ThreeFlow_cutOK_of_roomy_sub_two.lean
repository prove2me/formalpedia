-- Prove2me | Theorems.hex_95.hex_e5.Thm_ThreeFlow_cutOK_of_roomy_sub_two
-- name    : ThreeFlow.cutOK_of_roomy_sub_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:01:01.298234+00:00
-- url     : https://prove2.me/theorems/95e5508e-6c40-5724-975c-ec6118a05092
-- title:
--   Three Flow: cut OK of roomy sub two
-- statement:
--   The Three Flow construction uses the cut OK of roomy sub two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L138-L142
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L138-L142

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

theorem ThreeFlow.cutOK_of_roomy_sub_two {d : ℕ} {b : ZMod 3} (h : Roomy d b) : CutOK (d - 2) b := by sorry
