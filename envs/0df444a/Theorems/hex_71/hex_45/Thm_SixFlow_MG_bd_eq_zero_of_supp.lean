-- Prove2me | Theorems.hex_71.hex_45.Thm_SixFlow_MG_bd_eq_zero_of_supp
-- name    : SixFlow.MG.bd_eq_zero_of_supp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:58:22.407377+00:00
-- url     : https://prove2.me/theorems/7145ce04-3800-5793-af34-0f9fe4df9274
-- title:
--   MG: bd eq zero of supp
-- statement:
--   The MG construction uses the bd eq zero of supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L157-L165
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L157-L165

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}

theorem SixFlow.MG.bd_eq_zero_of_supp {f : E → A} {T : Finset V} (hf : ∀ e, e ∉ M.ins T → f e = 0)
    {v : V} (hv : v ∉ T) : M.bd f v = 0 := by sorry
