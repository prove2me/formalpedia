-- Prove2me | Theorems.hex_84.hex_ef.Thm_ThreeFlow_zmod3_cases
-- name    : ThreeFlow.zmod3_cases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:00:36.50523+00:00
-- url     : https://prove2.me/theorems/84ef654a-e5b8-5592-9664-363daca1719b
-- title:
--   Three Flow: zmod3 cases
-- statement:
--   The Three Flow construction uses the zmod3 cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L170-L171
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L170-L171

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

theorem ThreeFlow.zmod3_cases (b : ZMod 3) : b = 0 ∨ b = 1 ∨ b = -1 := by sorry
