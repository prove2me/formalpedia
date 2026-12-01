-- Prove2me | Theorems.hex_d7.hex_e8.Thm_ThreeFlow_Inst_kappa_neg
-- name    : ThreeFlow.Inst.kappa_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:46:35.400773+00:00
-- url     : https://prove2.me/theorems/d7e8c896-90e8-50d0-b76c-6ca7ae24e478
-- title:
--   Inst: kappa neg
-- statement:
--   The Inst construction uses the kappa neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L169-L172
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L169-L172

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}

theorem ThreeFlow.Inst.kappa_neg (M : MG V E) (g : E → ZMod 3) (v : V) (e : E) :
    kappa M (-g) v e = -kappa M g v e := by sorry
