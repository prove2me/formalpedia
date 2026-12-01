-- Prove2me | Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
-- name    : ThreeFlow.Inst.contrRoot_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:15:52.248222+00:00
-- url     : https://prove2.me/theorems/70388dae-2b2d-5cba-aebe-5aeeff40d970
-- title:
--   Inst: contr Root z
-- statement:
--   The Inst construction uses the contr Root z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L42-L42
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L42-L42

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {g : E → ZMod 3}

theorem ThreeFlow.Inst.contrRoot_z : (I.contrRoot A g).z = I.z := by sorry

attribute [defeq] ThreeFlow.Inst.contrRoot_z
