-- Prove2me | Theorems.hex_72.hex_22.Thm_ThreeFlow_cut_card_submod
-- name    : ThreeFlow.cut_card_submod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:03:16.202932+00:00
-- url     : https://prove2.me/theorems/72229afa-c566-5117-bc26-5528b31df867
-- title:
--   Three Flow: cut card submod
-- statement:
--   **Submodularity of cuts.**
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L123-L131
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L123-L131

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

theorem ThreeFlow.cut_card_submod (M : MG V E) (X Y : Finset V) :
    (M.cut X).card + (M.cut Y).card =
      (M.cut (X ∩ Y)).card + (M.cut (X ∪ Y)).card + 2 * ebtw M (X \ Y) (Y \ X) := by sorry
