-- Prove2me | Theorems.hex_6e.hex_e1.Thm_Scott1980_Neighborhood_Exercise724_pointwiseBin_isComputable
-- name    : Scott1980.Neighborhood.Exercise724.pointwiseBin_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:24:39.817816+00:00
-- url     : https://prove2.me/theorems/6ee1ba0c-718f-5f2b-95df-dc71f9a43e65
-- title:
--   Exercise724: pointwise Bin is Computable
-- statement:
--   **`pointwiseBin` preserves computability.** If `h : V₀ × V₁ → V₂` is computable, then so is
--   `pointwiseBin h : (L → V₀) × (L → V₁) → (L → V₂)`, by the same composition-closure argument as
--   `postcompose` (projections, pairing, `eval`, and `curry` are all computable).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1449-L1476
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1449-L1476

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Example12 (Token zero one)
variable {β γ δ : Type*}

theorem Scott1980.Neighborhood.Exercise724.pointwiseBin_isComputable {V₀ : NeighborhoodSystem β} {V₁ : NeighborhoodSystem γ}
    {V₂ : NeighborhoodSystem δ} {P₀ : ComputablePresentation V₀} {P₁ : ComputablePresentation V₁}
    {P₂ : ComputablePresentation V₂} (d₀ : LFunData P₀) (d₁ : LFunData P₁) (d₂ : LFunData P₂)
    {h : ApproximableMap (prod V₀ V₁) V₂} (hh : IsComputableMap (prodPresentation P₀ P₁) P₂ h) :
    IsComputableMap (prodPresentation d₀.pres d₁.pres) d₂.pres (pointwiseBin h) := by sorry
