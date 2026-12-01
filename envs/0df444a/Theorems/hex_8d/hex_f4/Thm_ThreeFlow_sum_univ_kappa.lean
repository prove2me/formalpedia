-- Prove2me | Theorems.hex_8d.hex_f4.Thm_ThreeFlow_sum_univ_kappa
-- name    : ThreeFlow.sum_univ_kappa
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:07:43.217511+00:00
-- url     : https://prove2.me/theorems/8df47d28-2fad-59a7-a652-4ea9965841fd
-- title:
--   Three Flow: sum univ kappa
-- statement:
--   The Three Flow construction uses the sum univ kappa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L43-L45
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L43-L45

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

theorem ThreeFlow.sum_univ_kappa (M : MG V E) (g : E → ZMod 3) (e : E) : ∑ v, kappa M g v e = 0 := by sorry
