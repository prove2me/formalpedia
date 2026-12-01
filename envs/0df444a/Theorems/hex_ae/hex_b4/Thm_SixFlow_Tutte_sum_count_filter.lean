-- Prove2me | Theorems.hex_ae.hex_b4.Thm_SixFlow_Tutte_sum_count_filter
-- name    : SixFlow.Tutte.sum_count_filter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:53:54.526982+00:00
-- url     : https://prove2.me/theorems/aeb4ab08-525d-5cc5-ad33-3af97524bc3a
-- title:
--   Tutte: sum count filter
-- statement:
--   The Tutte construction uses the sum count filter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L37-L54
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L37-L54

module
public import Mathlib
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.Tutte
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem SixFlow.Tutte.sum_count_filter {α : Type*} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (l : List α) :
    ∑ a ∈ univ.filter P, (l.count a : ℤ) = (l.countP (fun a => decide (P a)) : ℤ) := by sorry
