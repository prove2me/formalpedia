-- Prove2me | Theorems.hex_cf.hex_4f.Thm_ThreeFlow_bd_delE
-- name    : ThreeFlow.bd_delE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:07:22.477521+00:00
-- url     : https://prove2.me/theorems/cf4f6dce-c857-510b-9bb1-e4c34f4d5423
-- title:
--   Three Flow: bd del E
-- statement:
--   The Three Flow construction uses the bd del E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L177-L182
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L177-L182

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

theorem ThreeFlow.bd_delE (M : MG V E) (e : E) (g : E → ZMod 3) (v : V) :
    (delE M e).bd g v + kappa M g v e = M.bd g v := by sorry
