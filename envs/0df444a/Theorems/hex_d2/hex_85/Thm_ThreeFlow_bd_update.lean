-- Prove2me | Theorems.hex_d2.hex_85.Thm_ThreeFlow_bd_update
-- name    : ThreeFlow.bd_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:12:07.485441+00:00
-- url     : https://prove2.me/theorems/d285563b-cd6f-5979-b559-1f14e2ade6db
-- title:
--   Three Flow: bd update
-- statement:
--   Changing a function at one edge.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L155-L166
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L155-L166

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.bd_update (M : MG V E) (g : E → ZMod 3) (e : E) (x : ZMod 3) (v : V) :
    M.bd (Function.update g e x) v + kappa M g v e =
      M.bd g v + kappa M (Function.update g e x) v e := by sorry
