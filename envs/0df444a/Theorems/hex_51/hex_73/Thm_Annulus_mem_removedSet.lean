-- Prove2me | Theorems.hex_51.hex_73.Thm_Annulus_mem_removedSet
-- name    : Annulus.mem_removedSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:47.465601+00:00
-- url     : https://prove2.me/theorems/5173fc61-46a8-5494-80b5-1ed57ba0445c
-- title:
--   Annulus: mem removed Set
-- statement:
--   The Annulus construction uses the mem removed Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean#L34-L36
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean#L34-L36

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
open Classical

theorem Annulus.mem_removedSet {pairs : Finset (ι × ι)} {k : ι} :
    k ∈ removedSet pairs ↔ ∃ p ∈ pairs, k = p.1 ∨ k = p.2 := by sorry
