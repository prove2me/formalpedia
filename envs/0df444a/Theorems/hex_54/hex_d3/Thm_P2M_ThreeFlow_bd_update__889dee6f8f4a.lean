-- Prove2me | Theorems.hex_54.hex_d3.Thm_P2M_ThreeFlow_bd_update__889dee6f8f4a
-- name    : P2M_ThreeFlow_bd_update__889dee6f8f4a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:13:45.967932+00:00
-- url     : https://prove2.me/theorems/54d3ff10-a04f-54a0-b285-a3ed713dc723
-- title:
--   P2 M Three Flow bd update  889dee6f8f4a: P2 M Three Flow bd update  889dee6f8f4a
-- statement:
--   The P2 M Three Flow bd update  889dee6f8f4a construction uses the P2 M Three Flow bd update  889dee6f8f4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSplit.lean#L42-L46
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSplit.lean#L42-L46

module
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem P2M_ThreeFlow_bd_update__889dee6f8f4a (M : MG V E) (g : E → ZMod 3) (e : E) (x : ZMod 3) (v : V) :
    M.bd (Function.update g e x) v = M.bd g v + kappa M (fun _ => 1) v e * (x - g e) := by sorry

alias «ThreeFlow».«bd_update'» := P2M_ThreeFlow_bd_update__889dee6f8f4a
