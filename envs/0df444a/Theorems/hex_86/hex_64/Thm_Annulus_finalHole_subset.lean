-- Prove2me | Theorems.hex_86.hex_64.Thm_Annulus_finalHole_subset
-- name    : Annulus.finalHole_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:59.551036+00:00
-- url     : https://prove2.me/theorems/86640e5c-ab02-4b42-9c34-a639115d96ae
-- title:
--   Annulus: final Hole subset
-- statement:
--   The Annulus construction uses the final Hole subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean#L101-L114
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean#L101-L114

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
open Classical

theorem Annulus.finalHole_subset (P : ι → Plank) (pairs : Finset (ι × ι)) :
    finalHole P pairs ⊆ holeF P ∪ ⋃ k ∈ removedSet pairs, ((P k).carrier ∩ unitDisk) := by sorry
