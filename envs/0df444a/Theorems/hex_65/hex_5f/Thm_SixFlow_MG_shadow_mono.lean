-- Prove2me | Theorems.hex_65.hex_5f.Thm_SixFlow_MG_shadow_mono
-- name    : SixFlow.MG.shadow_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:56:58.467797+00:00
-- url     : https://prove2.me/theorems/655ff739-4d7d-514c-bfd7-ab9ab3ee1b9a
-- title:
--   MG: shadow mono
-- statement:
--   The MG construction uses the shadow mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L87-L91
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L87-L91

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

theorem SixFlow.MG.shadow_mono {Q Q' : Finset E} (h : Q ⊆ Q') : M.shadow Q ≤ M.shadow Q' := by sorry
