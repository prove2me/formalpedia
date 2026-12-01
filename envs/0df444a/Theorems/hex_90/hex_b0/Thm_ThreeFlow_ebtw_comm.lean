-- Prove2me | Theorems.hex_90.hex_b0.Thm_ThreeFlow_ebtw_comm
-- name    : ThreeFlow.ebtw_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:03:32.630076+00:00
-- url     : https://prove2.me/theorems/90b0a6ec-0dfc-5504-858f-d42fc858a86b
-- title:
--   Three Flow: ebtw comm
-- statement:
--   The Three Flow construction uses the ebtw comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L162-L167
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L162-L167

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

theorem ThreeFlow.ebtw_comm (M : MG V E) (X Y : Finset V) : ebtw M X Y = ebtw M Y X := by sorry
