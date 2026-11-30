-- Prove2me | Theorems.hex_65.hex_02.Thm_Scott1980_Neighborhood_Exercise724_postcompose_isComputable
-- name    : Scott1980.Neighborhood.Exercise724.postcompose_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:25:39.983562+00:00
-- url     : https://prove2.me/theorems/65021216-d2f7-41fe-997c-e970b6b73f69
-- title:
--   Exercise724: postcompose is Computable
-- statement:
--   **`postcompose` preserves computability.** If `h : V₁ → V₂` is computable, then so is
--   `postcompose h : (L → V₁) → (L → V₂)`, relative to any concrete function-space presentations built
--   from `LFunData` bundles: `eval` is computable (Theorem 7.5), composing with `h` stays computable
--   (Proposition 7.3), and `curry`-ing the result stays computable (Theorem 7.5 again).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1409-L1419
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1409-L1419

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Example12 (Token zero one)
variable {β γ δ : Type*}

theorem Scott1980.Neighborhood.Exercise724.postcompose_isComputable {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
    {P₁ : ComputablePresentation V₁} {P₂ : ComputablePresentation V₂}
    (d₁ : LFunData P₁) (d₂ : LFunData P₂) {h : ApproximableMap V₁ V₂}
    (hh : IsComputableMap P₁ P₂ h) :
    IsComputableMap d₁.pres d₂.pres (postcompose h) := by sorry
