-- Prove2me | Theorems.hex_50.hex_d5.Thm_Annulus_one_dim_cover
-- name    : Annulus.one_dim_cover
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:16.952457+00:00
-- url     : https://prove2.me/theorems/50d50952-cf5e-562b-b59b-9a75f4da8ad8
-- title:
--   Annulus: one dim cover
-- statement:
--   The Annulus construction uses the one dim cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/OneDim.lean#L31-L167
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/OneDim.lean#L31-L167

module
public import Mathlib
public import Definitions.hex_20.hex_f7.Def_PlanksLean_Overlap_OneDim
set_option autoImplicit true
@[expose] public section
public section
open Set
noncomputable section
open Annulus

theorem Annulus.one_dim_cover {α : Type*} {κ w C : ℝ} (hκ : 0 < κ) (hw : 0 < w) (hC : 2 * w ≤ C)
    (T : Finset α) (u : α → ℝ) :
    ∃ V : Finset α, ∃ r : α → ℝ, V ⊆ T ∧
      (↑V : Set α).PairwiseDisjoint (fun j => Icc (u j - r j) (u j + r j)) ∧
      (∀ j ∈ V, 0 < r j ∧ r j ≤ C) ∧
      (∀ j ∈ V, ∀ x ∈ Icc (u j - r j) (u j + r j),
        (∃ i ∈ T, |x - u i| ≤ w / 8) ∨
        ∃ s, 2 * w ≤ s ∧ s ≤ 2 * C ∧ κ * s / w ≤ (nearCount T u x s : ℝ)) ∧
      min (T.card * w / (16 * κ)) (2 * C / 3) ≤ ∑ j ∈ V, 2 * r j := by sorry
