-- Prove2me | Theorems.hex_6c.hex_76.Thm_ThreeFlow_cutOK_of_roomy_sub_one
-- name    : ThreeFlow.cutOK_of_roomy_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:00:53.906607+00:00
-- url     : https://prove2.me/theorems/6c768152-ecbc-5bc5-9ba1-cb9d78aa16b7
-- title:
--   Three Flow: cut OK of roomy sub one
-- statement:
--   The Three Flow construction uses the cut OK of roomy sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L131-L136
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L131-L136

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

theorem ThreeFlow.cutOK_of_roomy_sub_one {d : ℕ} {b c : ZMod 3} (h : Roomy d b) (hc : c ≠ 0) :
    CutOK (d - 1) (b + c) := by sorry
