-- Prove2me | Theorems.hex_d8.hex_75.Thm_ThreeFlow_cut_card_moveEnd
-- name    : ThreeFlow.cut_card_moveEnd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:18:59.151156+00:00
-- url     : https://prove2.me/theorems/d8755aa4-3740-551c-b484-9ba97266bdb1
-- title:
--   Three Flow: cut card move End
-- statement:
--   The Three Flow construction uses the cut card move End property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L41-L44
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L41-L44

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.cut_card_moveEnd (M : MG V E) (e : E) (u w : V) (A : Finset V) :
    ((moveEnd M e u w).cut A).card + chi M A e = (M.cut A).card + chi (moveEnd M e u w) A e := by sorry
