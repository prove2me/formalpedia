-- Prove2me | Theorems.hex_7c.hex_e7.Thm_Scott1980_Neighborhood_splitVMin_congr
-- name    : Scott1980.Neighborhood.splitVMin_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:22.419369+00:00
-- url     : https://prove2.me/theorems/7ce759c0-0b54-5c37-a0d8-e0a47c4fbbb4
-- title:
--   Neighborhood: split VMin congr
-- statement:
--   **The presentation-independence of `splitVMinLevel`/`splitVMinMask`**: two codes presenting the
--   *same* `V`-set share the same minimal `(level, mask)` pair — the crux fact, via `MinLevel.lean`'s
--   `minLevel_unique`, that ultimately delivers `splitVLeft_congr`/`splitVRight_congr` below.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L247-L251
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L247-L251

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.splitVMin_congr {n n' : ℕ} (hn : VX n = VX n') :
    splitVMinLevel n = splitVMinLevel n' ∧ splitVMinMask n = splitVMinMask n' := by sorry
