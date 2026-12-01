-- Prove2me | Theorems.hex_5e.hex_f4.Thm_SixFlow_MG_shadow_adj
-- name    : SixFlow.MG.shadow_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:56:58.582282+00:00
-- url     : https://prove2.me/theorems/5ef4a034-8454-5c42-beba-522f62ade3c9
-- title:
--   MG: shadow adj
-- statement:
--   The MG construction uses the shadow adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L83-L85
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L83-L85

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

theorem SixFlow.MG.shadow_adj {Q : Finset E} {a b : V} :
    (M.shadow Q).Adj a b ↔ (∃ e ∈ Q, s(M.src e, M.tgt e) = s(a, b)) ∧ a ≠ b := by sorry
