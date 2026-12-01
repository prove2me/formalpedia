-- Prove2me | Theorems.hex_55.hex_3b.Thm_ThreeFlow_Inst_delete_d
-- name    : ThreeFlow.Inst.delete_d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:08:15.21258+00:00
-- url     : https://prove2.me/theorems/553b5917-9195-53e2-98b3-5856f91e0bf9
-- title:
--   Inst: delete d
-- statement:
--   The Inst construction uses the delete d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L197-L201
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L197-L201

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

theorem ThreeFlow.Inst.delete_d (I : Inst V E) (e : E) (s : ZMod 3) (A : Finset V) :
    (I.delete e s).d A = I.d A - chi I.M A e := by sorry
