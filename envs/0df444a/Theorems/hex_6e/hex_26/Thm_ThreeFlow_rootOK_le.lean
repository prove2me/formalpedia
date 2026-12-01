-- Prove2me | Theorems.hex_6e.hex_26.Thm_ThreeFlow_rootOK_le
-- name    : ThreeFlow.rootOK_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:01:20.073069+00:00
-- url     : https://prove2.me/theorems/6e26dba4-c542-4ee4-9308-c453109aac8e
-- title:
--   Three Flow: root OK le
-- statement:
--   The Three Flow construction uses the root OK le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L110-L111
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L110-L111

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

theorem ThreeFlow.rootOK_le {d : ℕ} {b : ZMod 3} (h : RootOK d b) : d ≤ 7 := by sorry
