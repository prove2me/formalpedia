-- Prove2me | Theorems.hex_d7.hex_1c.Thm_ThreeFlow_rootOK_sub_one
-- name    : ThreeFlow.rootOK_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:01:05.06112+00:00
-- url     : https://prove2.me/theorems/d71ced50-5b55-53fd-aee9-f6f2279e7534
-- title:
--   Three Flow: root OK sub one
-- statement:
--   The Three Flow construction uses the root OK sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L154-L159
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L154-L159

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

theorem ThreeFlow.rootOK_sub_one {d : ℕ} {b c : ZMod 3} (h : RootOK d b) (hc : c ≠ 0) :
    RootOK (d - 1) (b + c) := by sorry
