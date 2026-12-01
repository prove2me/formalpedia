-- Prove2me | Theorems.hex_a6.hex_b5.Thm_ThreeFlow_bs_sdiff
-- name    : ThreeFlow.bs_sdiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:38:56.682757+00:00
-- url     : https://prove2.me/theorems/a6b5214a-2c3c-5ed4-ac5b-88783ae29554
-- title:
--   Three Flow: bs sdiff
-- statement:
--   The Three Flow construction uses the bs sdiff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSix.lean#L57-L59
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSix.lean#L57-L59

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

theorem ThreeFlow.bs_sdiff {I : Inst V E} {A B : Finset V} (h : B ⊆ A) : I.bs (A \ B) = I.bs A - I.bs B := by sorry
