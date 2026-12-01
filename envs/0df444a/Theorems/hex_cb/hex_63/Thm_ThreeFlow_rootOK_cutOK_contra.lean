-- Prove2me | Theorems.hex_cb.hex_63.Thm_ThreeFlow_rootOK_cutOK_contra
-- name    : ThreeFlow.rootOK_cutOK_contra
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:16.812193+00:00
-- url     : https://prove2.me/theorems/cb63e900-9d5a-5921-8c22-9458b0add088
-- title:
--   Three Flow: root OK cut OK contra
-- statement:
--   The Three Flow construction uses the root OK cut OK contra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L432-L437
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L432-L437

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

theorem ThreeFlow.rootOK_cutOK_contra {d d' t : ℕ} {b : ZMod 3} (h : RootOK d b) (h' : CutOK d' (-b))
    (hd : d' + 4 = d + 2 * t) (ht : t ≤ 1) : False := by sorry
