-- Prove2me | Theorems.hex_c3.hex_26.Thm_ThreeFlow_Ends_chi_of_not_mem
-- name    : ThreeFlow.Ends.chi_of_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:35:42.918372+00:00
-- url     : https://prove2.me/theorems/c326b95d-86db-53c9-a936-298ec8ba337f
-- title:
--   Ends: chi of not mem
-- statement:
--   The Ends construction uses the chi of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowAbsorb.lean#L50-L53
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowAbsorb.lean#L50-L53

module
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.Ends.chi_of_not_mem {M : MG V E} {e : E} {a b : V} (h : Ends M e a b) {A : Finset V}
    (ha : a ∉ A) : chi M A e = if b ∈ A then 1 else 0 := by sorry
