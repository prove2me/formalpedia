-- Prove2me | Theorems.hex_aa.hex_44.Thm_ThreeFlow_five_t4_arith
-- name    : ThreeFlow.five_t4_arith
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:42:45.547182+00:00
-- url     : https://prove2.me/theorems/aa444703-3241-57e9-bcca-4bf19d65bdfc
-- title:
--   Three Flow: five t4 arith
-- statement:
--   The Three Flow construction uses the five t4 arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L37-L47
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L37-L47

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

theorem ThreeFlow.five_t4_arith {dB dB' dZ dY e : ℕ} {bB bB' bZ bY : ZMod 3}
    (h : dB + dB' = dZ + dY + 2 * e) (hb : bB + bB' = bZ + bY) (hB : DangV dB bB)
    (hB' : DangV dB' bB') (hZ : Fine dZ bZ)
    (hY : (dY = 8 ∧ bY = 0) ∨ ∃ D' t : ℕ, D' + 2 * t = 5 + dY ∧ 4 ≤ t ∧ Roomy D' (bY + 1)) :
    False := by sorry
