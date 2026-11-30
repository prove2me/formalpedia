-- Prove2me | Theorems.hex_4a.hex_20.Thm_Scott1980_Neighborhood_Exercise113_branch_isTotal
-- name    : Scott1980.Neighborhood.Exercise113.branch_isTotal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:58:33.50944+00:00
-- url     : https://prove2.me/theorems/4a207c6d-c4cd-5a44-b1c5-62a84d4475f6
-- title:
--   Exercise113: branch is Total
-- statement:
--   **Exercise 1.13 (total elements).** Each infinite path `p` gives a *total* (maximal) element
--   `branch p`: any `y` it approximates approximates it back. (These maximal elements are exactly the
--   limit nodes along the top of the binary-tree picture.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise113.lean#L100-L109
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise113.lean#L100-L109

import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
import Mathlib.Tactic
import Definitions.hex_49.hex_84.Def_Scott1980_Neighborhood_Exercise113
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise113
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Exercise113.branch_isTotal (p : ℕ → Bool) : B.IsTotal (branch p) := by sorry
