-- Prove2me | Theorems.hex_a6.hex_64.Thm_ThreeFlow_Ends_chi_eq
-- name    : ThreeFlow.Ends.chi_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:22:28.434825+00:00
-- url     : https://prove2.me/theorems/a6644361-3d5a-574f-8779-1cb089bcd56c
-- title:
--   Ends: chi eq
-- statement:
--   The Ends construction uses the chi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L66-L68
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L66-L68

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

theorem ThreeFlow.Ends.chi_eq (h : Ends M e a b) (A : Finset V) :
    chi M A e = if (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∈ A) then 1 else 0 := by sorry
