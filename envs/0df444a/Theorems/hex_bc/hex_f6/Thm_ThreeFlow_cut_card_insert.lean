-- Prove2me | Theorems.hex_bc.hex_f6.Thm_ThreeFlow_cut_card_insert
-- name    : ThreeFlow.cut_card_insert
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:03:29.050012+00:00
-- url     : https://prove2.me/theorems/bcf60b29-af57-57e3-96bb-ae3983842493
-- title:
--   Three Flow: cut card insert
-- statement:
--   Adding a vertex to a set.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L134-L160
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L134-L160

module
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.cut_card_insert (M : MG V E) (Y : Finset V) {x : V} (hx : x ∉ Y) :
    (M.cut (insert x Y)).card + 2 * ebtw M {x} Y = (M.cut {x}).card + (M.cut Y).card := by sorry
