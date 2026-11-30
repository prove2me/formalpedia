-- Prove2me | Theorems.hex_65.hex_14.Thm_Scott1980_Neighborhood_NeighborhoodSystem_monoFix_isFixed
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.monoFix_isFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:59:17.708139+00:00
-- url     : https://prove2.me/theorems/65142a2a-f706-54c2-a41c-94a5d1c77e55
-- title:
--   Neighborhood System: mono Fix is Fixed
-- statement:
--   **Exercise 4.13(1) (Scott 1981, PRG-19).** `monoFix f ha` is a fixed point: `f(b) = b`. (After
--   `f(b) ⊑ b`, monotonicity gives `f(f(b)) ⊑ f(b)`, so `f(b)` is itself a pre-fixed point, whence
--   `b ⊑ f(b)`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean#L86-L91
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean#L86-L91

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.monoFix_isFixed (f : V.Element → V.Element) (hf : Monotone f) {a : V.Element}
    (ha : f a ≤ a) : f (monoFix f ha) = monoFix f ha := by sorry
