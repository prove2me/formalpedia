-- Prove2me | Theorems.hex_54.hex_9b.Thm_ThreeFlow_Inst_five_heavy_contra
-- name    : ThreeFlow.Inst.five_heavy_contra
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:43:21.929532+00:00
-- url     : https://prove2.me/theorems/549bc703-4bb0-564d-bc2e-a1ff31bcb968
-- title:
--   Inst: five heavy contra
-- statement:
--   The Inst construction uses the five heavy contra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L240-L262
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L240-L262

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
include hR htype hx

theorem ThreeFlow.Inst.five_heavy_contra {a : V} (ha5 : I.d {a} = 5) (hax : 1 ≤ ebtw I.M {a} {x})
    {S S' : Finset V} (hSW : S ⊆ I.W.erase x) (hS'W : S' ⊆ I.W.erase x) (haS : a ∈ S)
    (haS' : a ∈ S') (hS : DangV (I.d S) (I.bs S)) (hS' : DangV (I.d S') (I.bs S'))
    (hSS' : S ∩ S' = {a}) : False := by sorry
