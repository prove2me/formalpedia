-- Prove2me | Theorems.hex_8f.hex_de.Thm_ThreeFlow_Ends_kappa_one_sq
-- name    : ThreeFlow.Ends.kappa_one_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:22:38.315064+00:00
-- url     : https://prove2.me/theorems/8fde6ac0-0197-5e5a-8f09-b5040a3c4c46
-- title:
--   Ends: kappa one sq
-- statement:
--   The Ends construction uses the kappa one sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L57-L59
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L57-L59

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {e : E} {a b : V}

theorem ThreeFlow.Ends.kappa_one_sq (h : Ends M e a b) (hab : a ≠ b) :
    kappa M (fun _ => 1) a e * kappa M (fun _ => 1) a e = 1 := by sorry
