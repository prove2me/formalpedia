-- Prove2me | Theorems.hex_88.hex_b4.Thm_Scott1980_Neighborhood_canonCode_ne_zero
-- name    : Scott1980.Neighborhood.canonCode_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:53:08.734381+00:00
-- url     : https://prove2.me/theorems/88b43e05-8606-4467-8135-157b7e95b927
-- title:
--   Neighborhood: canon Code ne zero
-- statement:
--   `canonCode c` is never the `0` (empty-list) code.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/UComputablePresentation.lean#L368-L370
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/UComputablePresentation.lean#L368-L370

import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.canonCode_ne_zero (c : ℕ) : canonCode c ≠ 0 := by sorry
