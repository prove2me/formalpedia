-- Prove2me | Theorems.hex_b4.hex_ed.Thm_ThreeFlow_card_cut_eq_sdiff_add
-- name    : ThreeFlow.card_cut_eq_sdiff_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:03:11.668995+00:00
-- url     : https://prove2.me/theorems/b4ed462c-5035-5496-9ff7-efa7e84e248e
-- title:
--   Three Flow: card cut eq sdiff add
-- statement:
--   The Three Flow construction uses the card cut eq sdiff add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L49-L62
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L49-L62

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

theorem ThreeFlow.card_cut_eq_sdiff_add (M : MG V E) (A : Finset V) (F : Finset E) :
    (M.cut A).card = ((M.cut A) \ F).card + ∑ e ∈ F, chi M A e := by sorry
