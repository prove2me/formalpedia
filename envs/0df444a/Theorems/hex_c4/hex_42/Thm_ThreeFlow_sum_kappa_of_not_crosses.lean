-- Prove2me | Theorems.hex_c4.hex_42.Thm_ThreeFlow_sum_kappa_of_not_crosses
-- name    : ThreeFlow.sum_kappa_of_not_crosses
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:07:21.59766+00:00
-- url     : https://prove2.me/theorems/c4429bf6-1cc6-5cdb-bfd7-ef30189f6467
-- title:
--   Three Flow: sum kappa of not crosses
-- statement:
--   The Three Flow construction uses the sum kappa of not crosses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L47-L51
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L47-L51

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

theorem ThreeFlow.sum_kappa_of_not_crosses {M : MG V E} {A : Finset V} {e : E} (h : ¬ Crosses M A e)
    (g : E → ZMod 3) : ∑ v ∈ A, kappa M g v e = 0 := by sorry
