-- Prove2me | Theorems.hex_68.hex_de.Thm_ThreeFlow_agreeOff_moveEnd
-- name    : ThreeFlow.agreeOff_moveEnd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:18:56.088989+00:00
-- url     : https://prove2.me/theorems/68de3c1c-5a75-5320-8b51-b34f5d61b74f
-- title:
--   Three Flow: agree Off move End
-- statement:
--   The Three Flow construction uses the agree Off move End property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L36-L39
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L36-L39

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

theorem ThreeFlow.agreeOff_moveEnd (M : MG V E) (e : E) (u w : V) : AgreeOff M (moveEnd M e u w) {e} := by sorry
