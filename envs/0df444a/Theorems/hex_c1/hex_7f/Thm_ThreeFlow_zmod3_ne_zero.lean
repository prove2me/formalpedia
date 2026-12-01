-- Prove2me | Theorems.hex_c1.hex_7f.Thm_ThreeFlow_zmod3_ne_zero
-- name    : ThreeFlow.zmod3_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:01:25.358325+00:00
-- url     : https://prove2.me/theorems/c17f69ea-9e11-573b-b51e-6f3e3828cd7c
-- title:
--   Three Flow: zmod3 ne zero
-- statement:
--   The Three Flow construction uses the zmod3 ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L173-L177
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L173-L177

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

theorem ThreeFlow.zmod3_ne_zero {b : ZMod 3} (h : b ≠ 0) : b = 1 ∨ b = -1 := by sorry
