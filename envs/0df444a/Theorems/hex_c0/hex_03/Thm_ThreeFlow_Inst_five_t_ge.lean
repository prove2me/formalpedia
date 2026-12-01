-- Prove2me | Theorems.hex_c0.hex_03.Thm_ThreeFlow_Inst_five_t_ge
-- name    : ThreeFlow.Inst.five_t_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:43:06.918582+00:00
-- url     : https://prove2.me/theorems/c0036ce6-e8d8-5655-b102-756446429ee0
-- title:
--   Inst: five t ge
-- statement:
--   The Inst construction uses the five t ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L163-L166
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L163-L166

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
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
variable (hI : I.Good) (hR : I.NoTight)
  (htype : ∀ w ∈ I.W, (I.d {w} = 5 ∧ I.β w = 1) ∨ (I.d {w} = 6 ∧ I.β w = -1))
  {x : V} (hx : x ∈ I.W) (hdx : I.d {x} = 5) (hβx : I.β x = 1)

theorem ThreeFlow.Inst.five_t_ge {Y : Finset V} (hxY : x ∉ Y) (F : Finset E) (hF : F ⊆ I.M.cut {x})
    (hFY : ∀ e ∈ F, other I.M x e ∈ Y) : F.card ≤ ebtw I.M {x} Y := by sorry
