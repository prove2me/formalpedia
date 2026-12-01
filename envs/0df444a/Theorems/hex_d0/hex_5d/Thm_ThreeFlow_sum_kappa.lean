-- Prove2me | Theorems.hex_d0.hex_5d.Thm_ThreeFlow_sum_kappa
-- name    : ThreeFlow.sum_kappa
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:07:22.602591+00:00
-- url     : https://prove2.me/theorems/d05dc48b-344e-583f-97ea-cd8fc8c7c606
-- title:
--   Three Flow: sum kappa
-- statement:
--   The Three Flow construction uses the sum kappa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L33-L41
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L33-L41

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

theorem ThreeFlow.sum_kappa (M : MG V E) (g : E → ZMod 3) (A : Finset V) (e : E) :
    ∑ v ∈ A, kappa M g v e =
      if e ∈ M.act then (if M.tgt e ∈ A then g e else 0) - (if M.src e ∈ A then g e else 0)
      else 0 := by sorry
