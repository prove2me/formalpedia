-- Prove2me | Theorems.hex_8a.hex_02.Thm_ThreeFlow_kappa_delE_of_ne
-- name    : ThreeFlow.kappa_delE_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:35:15.513169+00:00
-- url     : https://prove2.me/theorems/8a021c38-1d93-521b-9011-806ccdff1b2d
-- title:
--   Three Flow: kappa del E of ne
-- statement:
--   The Three Flow construction uses the kappa del E of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowAbsorb.lean#L31-L35
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowAbsorb.lean#L31-L35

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

theorem ThreeFlow.kappa_delE_of_ne (M : MG V E) {e e' : E} (h : e' ≠ e) (g : E → ZMod 3) (v : V) :
    kappa (delE M e) g v e' = kappa M g v e' := by sorry
