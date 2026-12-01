-- Prove2me | Theorems.hex_cf.hex_16.Thm_ThreeFlow_Ends_of_src_tgt
-- name    : ThreeFlow.Ends.of_src_tgt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:30:22.729643+00:00
-- url     : https://prove2.me/theorems/cf16f42d-80cd-5557-9776-a49c9b1f0e15
-- title:
--   Ends: of src tgt
-- statement:
--   The Ends construction uses the of src tgt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L60-L60
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L60-L60

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {e : E} {a b x y : V}

theorem ThreeFlow.Ends.of_src_tgt (he : e ∈ M.act) : Ends M e (M.src e) (M.tgt e) := by sorry
