-- Prove2me | Theorems.hex_7b.hex_e1.Thm_ThreeFlow_chi_eq_zero
-- name    : ThreeFlow.chi_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:07:23.024663+00:00
-- url     : https://prove2.me/theorems/7be16433-f586-5f7c-90b1-4124dfa3b149
-- title:
--   Three Flow: chi eq zero
-- statement:
--   The Three Flow construction uses the chi eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L71-L72
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L71-L72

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

theorem ThreeFlow.chi_eq_zero {M : MG V E} {A : Finset V} {e : E} (h : ¬ Crosses M A e) : chi M A e = 0 := by sorry
