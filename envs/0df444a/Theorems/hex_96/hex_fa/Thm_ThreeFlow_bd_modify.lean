-- Prove2me | Theorems.hex_96.hex_fa.Thm_ThreeFlow_bd_modify
-- name    : ThreeFlow.bd_modify
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:03:25.186485+00:00
-- url     : https://prove2.me/theorems/96faf19a-6c0f-53ab-941e-c7e0151a21fc
-- title:
--   Three Flow: bd modify
-- statement:
--   Net inflows of two multigraphs agreeing outside `F`.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L92-L109
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L92-L109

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

theorem ThreeFlow.bd_modify {M M' : MG V E} {F : Finset E} (h : AgreeOff M M' F) (g : E → ZMod 3) (v : V) :
    M'.bd g v + ∑ e ∈ F, kappa M g v e = M.bd g v + ∑ e ∈ F, kappa M' g v e := by sorry
