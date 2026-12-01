-- Prove2me | Theorems.hex_7a.hex_7a.Thm_SixFlow_MG_Ev_union
-- name    : SixFlow.MG.Ev.union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:57:33.136879+00:00
-- url     : https://prove2.me/theorems/7a7affa5-f390-5a0c-a110-97e7247d81b7
-- title:
--   Ev: union
-- statement:
--   The Ev construction uses the union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L200-L203
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L200-L203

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

theorem SixFlow.MG.Ev.union {F G : Finset E} (hF : M.Ev F) (hG : M.Ev G) (h : Disjoint F G) :
    M.Ev (F ∪ G) := by sorry
