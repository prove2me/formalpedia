-- Prove2me | Theorems.hex_b8.hex_72.Thm_Scott1980_Neighborhood_levelSet_presentable_imp_self
-- name    : Scott1980.Neighborhood.levelSet_presentable_imp_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:28:02.832609+00:00
-- url     : https://prove2.me/theorems/b872ae76-06b6-53c3-a878-04b16a2cc063
-- title:
--   Neighborhood: level Set presentable imp self
-- statement:
--   **If `levelSet k m` is presentable at level `j ≤ k` via *any* mask `m'` at all, it is already
--   presentable there via the canonical witness `myModPow2 m (2 ^ j)` built from `m` alone.** The
--   genuinely new content of `(e)(d)(i)`: two direct specializations of the hypothesis (at `n = i` and
--   at `n = i % 2 ^ j`, for each bit position `i < 2 ^ k`) pin down `m`'s own bits without any
--   induction.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L262-L285
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L262-L285

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.levelSet_presentable_imp_self {k j m m' : ℕ} (hj : j ≤ k)
    (h : levelSet j m' = levelSet k m) : levelSet k m = levelSet j m := by sorry
