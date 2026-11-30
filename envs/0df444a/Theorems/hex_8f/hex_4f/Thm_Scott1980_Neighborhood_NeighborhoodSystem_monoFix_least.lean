-- Prove2me | Theorems.hex_8f.hex_4f.Thm_Scott1980_Neighborhood_NeighborhoodSystem_monoFix_least
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.monoFix_least
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:00:20.355811+00:00
-- url     : https://prove2.me/theorems/8f4ff811-4b90-5ace-b0a4-ec935917fe98
-- title:
--   Neighborhood System: mono Fix least
-- statement:
--   **Exercise 4.13(1) (Scott 1981, PRG-19).** `monoFix f ha` is the *least* fixed point: any `y`
--   with `f(y) = y` satisfies `b ⊑ y`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean#L95-L97
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean#L95-L97

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.monoFix_least (f : V.Element → V.Element) {a : V.Element} (ha : f a ≤ a)
    {y : V.Element} (hy : f y = y) : monoFix f ha ≤ y := by sorry
