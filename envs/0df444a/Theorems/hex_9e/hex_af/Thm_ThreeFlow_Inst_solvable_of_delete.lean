-- Prove2me | Theorems.hex_9e.hex_af.Thm_ThreeFlow_Inst_solvable_of_delete
-- name    : ThreeFlow.Inst.solvable_of_delete
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:07:42.275261+00:00
-- url     : https://prove2.me/theorems/9eafd506-e5df-5e69-8330-f4988718a3c3
-- title:
--   Inst: solvable of delete
-- statement:
--   The Inst construction uses the solvable of delete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L250-L274
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L250-L274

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
open ThreeFlow.Inst

theorem ThreeFlow.Inst.solvable_of_delete {I : Inst V E} {e : E} {s : ZMod 3} (hs : s ≠ 0)
    (hsD : e ∈ I.M.cut {I.z} → s = I.D e) (h : (I.delete e s).Solvable) : I.Solvable := by sorry
