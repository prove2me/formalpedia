-- Prove2me | Theorems.hex_90.hex_2c.Thm_SixFlow_MG_ind_apply
-- name    : SixFlow.MG.ind_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:58:05.686772+00:00
-- url     : https://prove2.me/theorems/902c6be2-6946-567f-9711-2bd84eeaa6f0
-- title:
--   MG: ind apply
-- statement:
--   The MG construction uses the ind apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L93-L93
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L93-L93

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

theorem SixFlow.MG.ind_apply (F : Finset E) (a : A) (e : E) : ind F a e = if e ∈ F then a else 0 := by sorry
