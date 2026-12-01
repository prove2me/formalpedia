-- Prove2me | Theorems.hex_9e.hex_4d.Thm_ThreeFlow_ebtw_single_eq
-- name    : ThreeFlow.ebtw_single_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:38:55.131585+00:00
-- url     : https://prove2.me/theorems/9e4dc109-62a8-563b-8705-17ec61a4850f
-- title:
--   Three Flow: ebtw single eq
-- statement:
--   The Three Flow construction uses the ebtw single eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSix.lean#L31-L55
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSix.lean#L31-L55

module
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.ebtw_single_eq (M : MG V E) {x : V} {Y : Finset V} (hxY : x ∉ Y) :
    ebtw M {x} Y = ((M.cut {x}).filter fun e => other M x e ∈ Y).card := by sorry
