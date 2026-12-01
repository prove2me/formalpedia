-- Prove2me | Theorems.hex_6b.hex_69.Thm_SixFlow_MG_support_subset_of_ins
-- name    : SixFlow.MG.support_subset_of_ins
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:58:53.807444+00:00
-- url     : https://prove2.me/theorems/6b69e127-821e-5f96-bf11-3c3412b4407b
-- title:
--   MG: support subset of ins
-- statement:
--   The MG construction uses the support subset of ins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L225-L228
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L225-L228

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

theorem SixFlow.MG.support_subset_of_ins {Q : Finset E} {T : Finset V} (hQ : Q ⊆ M.ins T) {a b : V}
    (ha : a ∈ T) (p : (M.shadow Q).Walk a b) : ∀ v ∈ p.support, v ∈ T := by sorry
