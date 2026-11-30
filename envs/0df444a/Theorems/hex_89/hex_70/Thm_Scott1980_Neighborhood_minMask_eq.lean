-- Prove2me | Theorems.hex_89.hex_70.Thm_Scott1980_Neighborhood_minMask_eq
-- name    : Scott1980.Neighborhood.minMask_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:28:37.300718+00:00
-- url     : https://prove2.me/theorems/8970cd9e-817c-5045-b4be-8fbb5eae9865
-- title:
--   Neighborhood: min Mask eq
-- statement:
--   **`minMask` is presentation-independent**: two presentations of the same set have the same
--   minimal mask. Combined with `minLevel_eq`, this is `(e)(d)(i)`'s crux fact, delivering
--   `ComputableBisection.left_congr`/`right_congr` for `(e)(d)(ii)`'s rerouted split.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L315-L322
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L315-L322

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.minMask_eq {k₁ m₁ k₂ m₂ : ℕ} (h : levelSet k₁ m₁ = levelSet k₂ m₂) :
    minMask k₁ m₁ = minMask k₂ m₂ := by sorry
