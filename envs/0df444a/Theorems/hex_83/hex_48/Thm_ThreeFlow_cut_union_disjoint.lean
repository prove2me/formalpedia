-- Prove2me | Theorems.hex_83.hex_48.Thm_ThreeFlow_cut_union_disjoint
-- name    : ThreeFlow.cut_union_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:36:50.600167+00:00
-- url     : https://prove2.me/theorems/83487f1d-59df-5dd4-9d9c-5424ee027e85
-- title:
--   Three Flow: cut union disjoint
-- statement:
--   The Three Flow construction uses the cut union disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean#L36-L41
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean#L36-L41

module
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.cut_union_disjoint (M : MG V E) {X Y : Finset V} (h : Disjoint X Y) :
    (M.cut (X ∪ Y)).card + 2 * ebtw M X Y = (M.cut X).card + (M.cut Y).card := by sorry
