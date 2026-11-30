-- Prove2me | Theorems.hex_8d.hex_29.Thm_Scott1980_Neighborhood_Exercise514_tag_surjective
-- name    : Scott1980.Neighborhood.Exercise514.tag_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:21.810375+00:00
-- url     : https://prove2.me/theorems/8d291d8c-68cf-5187-85ad-6d947e5500f0
-- title:
--   Exercise514: tag surjective
-- statement:
--   **The tag is onto**: every `c : ℕ` decodes as some `tag ns m`. Strong induction on `c`,
--   decreasing via `num_succ_left_gt`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L117-L127
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L117-L127

import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
import Mathlib.Data.List.Basic
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise514
open Scott1980.Neighborhood.Exercise513

theorem Scott1980.Neighborhood.Exercise514.tag_surjective (c : ℕ) : ∃ ns m, tag ns m = c := by sorry
