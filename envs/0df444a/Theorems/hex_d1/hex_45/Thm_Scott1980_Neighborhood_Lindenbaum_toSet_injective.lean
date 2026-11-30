-- Prove2me | Theorems.hex_d1.hex_45.Thm_Scott1980_Neighborhood_Lindenbaum_toSet_injective
-- name    : Scott1980.Neighborhood.Lindenbaum.toSet_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:46:38.180409+00:00
-- url     : https://prove2.me/theorems/d1455f02-49a9-455c-8f84-f4e931933bf6
-- title:
--   Lindenbaum: to Set injective
-- statement:
--   **`Lindenbaum.toSet` is injective.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813b.lean#L202-L209
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813b.lean#L202-L209

import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Lindenbaum.toSet_injective : Function.Injective Lindenbaum.toSet := by sorry
