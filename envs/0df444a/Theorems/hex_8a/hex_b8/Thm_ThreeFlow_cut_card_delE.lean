-- Prove2me | Theorems.hex_8a.hex_b8.Thm_ThreeFlow_cut_card_delE
-- name    : ThreeFlow.cut_card_delE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:08:01.087963+00:00
-- url     : https://prove2.me/theorems/8ab8d416-7c81-51e0-85b8-c55cd72ccebc
-- title:
--   Three Flow: cut card del E
-- statement:
--   The Three Flow construction uses the cut card del E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L170-L175
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L170-L175

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.cut_card_delE (M : MG V E) (e : E) (A : Finset V) :
    ((delE M e).cut A).card + chi M A e = (M.cut A).card := by sorry
