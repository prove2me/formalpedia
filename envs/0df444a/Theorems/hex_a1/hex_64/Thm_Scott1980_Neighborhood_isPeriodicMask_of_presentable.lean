-- Prove2me | Theorems.hex_a1.hex_64.Thm_Scott1980_Neighborhood_isPeriodicMask_of_presentable
-- name    : Scott1980.Neighborhood.isPeriodicMask_of_presentable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:28:18.773408+00:00
-- url     : https://prove2.me/theorems/a16447de-3adf-5315-9940-86b84847a680
-- title:
--   Neighborhood: is Periodic Mask of presentable
-- statement:
--   **Restated via `isPeriodicMask`**: presentability at a smaller level `j ≤ k`, witnessed by
--   *any* mask, already shows up as `isPeriodicMask k j m = 1`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L289-L291
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L289-L291

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.isPeriodicMask_of_presentable {k j m : ℕ} (hj : j ≤ k) {m' : ℕ}
    (h : levelSet j m' = levelSet k m) : isPeriodicMask k j m = 1 := by sorry
