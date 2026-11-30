-- Prove2me | Theorems.hex_b9.hex_67.Thm_Scott1980_Neighborhood_atomPairIdx0_mem
-- name    : Scott1980.Neighborhood.atomPairIdx0_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:16:13.719564+00:00
-- url     : https://prove2.me/theorems/b967e1f1-31ab-535c-aa10-8bf3c17866f7
-- title:
--   Neighborhood: atom Pair Idx0 mem
-- statement:
--   **Validity**: `atomPairIdx0`/`atomPairIdx1`'s recorded indices are always genuine `D₀`-side/
--   `D₁`-side neighbourhoods — junk or not — since `ComputablePresentation.mem_X` holds unconditionally
--   for every index (mirroring `Theorem88d.lean`'s `atomUCode_mem`/`U_mem_UX`, itself unconditional for
--   the same reason).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812d.lean#L1860-L1862
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812d.lean#L1860-L1862

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_df.hex_1d.Def_Scott1980_Neighborhood_Exercise718
import Definitions.hex_0f.hex_17.Def_Scott1980_Neighborhood_Exercise812d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Exercise718
variable {α β : Type*} {D₀ : NeighborhoodSystem α} {D₁ : NeighborhoodSystem β}
  (P₀ : ComputablePresentation D₀) (P₁ : ComputablePresentation D₁)
  (hDiff0 : IsComputableDiff P₀) (hDiff1 : IsComputableDiff P₁)
  (splitX : Set α → Set β → Set α → Set β × Set β) (hSplitX : IsComputableSplit P₀ P₁ splitX)
  (splitY : Set β → Set α → Set β → Set α × Set α) (hSplitY : IsComputableSplit P₁ P₀ splitY)
  (hD₀pos : D₀.IsPositive) (hD₀diff : D₀.DiffClosed) (hD₀nomin : D₀.NoMinimal)
  (hxSplit : SplitSpec' D₁ splitX)
  (hD₁pos : D₁.IsPositive) (hD₁diff : D₁.DiffClosed) (hD₁nomin : D₁.NoMinimal)
  (hySplit : SplitSpec' D₀ splitY)
  (hD₀mne : D₀.master.Nonempty) (hD₁mne : D₁.master.Nonempty)

theorem Scott1980.Neighborhood.atomPairIdx0_mem (n k : ℕ) :
    D₀.mem (P₀.X (atomPairIdx0 P₀ P₁ hDiff0 hDiff1 splitX hSplitX splitY hSplitY n k)) := by sorry
