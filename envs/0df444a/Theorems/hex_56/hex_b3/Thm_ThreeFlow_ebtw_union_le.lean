-- Prove2me | Theorems.hex_56.hex_b3.Thm_ThreeFlow_ebtw_union_le
-- name    : ThreeFlow.ebtw_union_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:36:53.545596+00:00
-- url     : https://prove2.me/theorems/56b3f3c6-f475-59d8-8b3f-d34340f6b813
-- title:
--   Three Flow: ebtw union le
-- statement:
--   The Three Flow construction uses the ebtw union le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean#L43-L49
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean#L43-L49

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

theorem ThreeFlow.ebtw_union_le (M : MG V E) (X Y Z : Finset V) :
    ebtw M (X ∪ Y) Z ≤ ebtw M X Z + ebtw M Y Z := by sorry
