-- Prove2me | Theorems.hex_64.hex_28.Thm_ThreeFlow_not_roomy_five
-- name    : ThreeFlow.not_roomy_five
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:42:45.42529+00:00
-- url     : https://prove2.me/theorems/6428a041-df5a-538e-a887-4ec0313fdbb7
-- title:
--   Three Flow: not roomy five
-- statement:
--   The Three Flow construction uses the not roomy five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L84-L86
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L84-L86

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

theorem ThreeFlow.not_roomy_five {b : ZMod 3} : ¬ Roomy 5 b := by sorry
