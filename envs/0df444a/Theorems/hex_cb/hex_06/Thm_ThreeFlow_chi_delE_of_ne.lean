-- Prove2me | Theorems.hex_cb.hex_06.Thm_ThreeFlow_chi_delE_of_ne
-- name    : ThreeFlow.chi_delE_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:35:15.65491+00:00
-- url     : https://prove2.me/theorems/cb062f63-e79d-5d45-807f-a18fc6cefcf9
-- title:
--   Three Flow: chi del E of ne
-- statement:
--   The Three Flow construction uses the chi del E of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowAbsorb.lean#L37-L41
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowAbsorb.lean#L37-L41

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

theorem ThreeFlow.chi_delE_of_ne (M : MG V E) {e e' : E} (h : e' ≠ e) (A : Finset V) :
    chi (delE M e) A e' = chi M A e' := by sorry
