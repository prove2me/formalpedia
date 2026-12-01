-- Prove2me | Theorems.hex_c7.hex_3a.Thm_ThreeFlow_Inst_flip_bs
-- name    : ThreeFlow.Inst.flip_bs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:33:36.501242+00:00
-- url     : https://prove2.me/theorems/c73a4021-c566-51d7-a6a2-8977f042885a
-- title:
--   Inst: flip bs
-- statement:
--   The Inst construction uses the flip bs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L81-L83
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L81-L83

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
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

theorem ThreeFlow.Inst.flip_bs (e : E) (A : Finset V) :
    (I.flip e).bs A = I.bs A + ∑ v ∈ A, kappa I.M I.D v e := by sorry
