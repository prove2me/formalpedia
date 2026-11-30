-- Prove2me | Theorems.hex_88.hex_47.Thm_Annulus_exists_max_partner
-- name    : Annulus.exists_max_partner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:10:29.868131+00:00
-- url     : https://prove2.me/theorems/88472500-9285-499c-af9b-eb9e75321f9f
-- title:
--   Annulus: exists max partner
-- statement:
--   A maximal candidate partner exists as soon as some candidate partner exists.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Pruning.lean#L64-L72
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Pruning.lean#L64-L72

module
public import Definitions.hex_a8.hex_38.Def_PlanksLean_Overlap_Cone
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle
public import Definitions.hex_e3.hex_a1.Def_PlanksLean_Overlap_Select
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem Annulus.exists_max_partner (P : ι → Plank) {S : Finset ι} {k l0 : ι} (hl0 : l0 ∈ S)
    (hc : IsCandidate P k l0) :
    ∃ l ∈ S, IsCandidate P k l ∧ ∀ m ∈ S, IsCandidate P k m →
      |inner ℝ (J (P k).n) (P m).n| ≤ |inner ℝ (J (P k).n) (P l).n| := by sorry
