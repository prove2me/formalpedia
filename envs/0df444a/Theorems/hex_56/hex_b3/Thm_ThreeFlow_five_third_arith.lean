-- Prove2me | Theorems.hex_56.hex_b3.Thm_ThreeFlow_five_third_arith
-- name    : ThreeFlow.five_third_arith
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:43:03.533237+00:00
-- url     : https://prove2.me/theorems/56b341be-24e4-5e98-a239-bd3dbca3401a
-- title:
--   Three Flow: five third arith
-- statement:
--   The Three Flow construction uses the five third arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L70-L78
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L70-L78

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

theorem ThreeFlow.five_third_arith {dB dZ dY e : ℕ} {bB bZ bY : ZMod 3}
    (h : 6 + dB = dZ + dY + 2 * e) (hb : bB = bZ + bY) (hB : DangV dB bB)
    (hY : Roomy dY bY) (hYn : ¬ DangV dY bY) (hZ : Fine dZ bZ) : dZ = 5 := by sorry
