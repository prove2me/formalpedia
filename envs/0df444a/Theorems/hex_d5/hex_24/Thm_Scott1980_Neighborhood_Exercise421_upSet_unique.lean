-- Prove2me | Theorems.hex_d5.hex_24.Thm_Scott1980_Neighborhood_Exercise421_upSet_unique
-- name    : Scott1980.Neighborhood.Exercise421.upSet_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:38.893055+00:00
-- url     : https://prove2.me/theorems/d52480be-8429-4a90-a08b-21df7e3f1b4f
-- title:
--   Exercise421: up Set unique
-- statement:
--   **Exercise 4.21 / 4.13(3) (Scott 1981, PRG-19).** `[·] = upSet` is the *unique* function with
--   `[0] = ℕ` and `[m⁺] = [m]⁺`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L133-L138
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L133-L138

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414

theorem Scott1980.Neighborhood.Exercise421.upSet_unique (s : ℕ → Set ℕ) (h0 : s 0 = Set.univ)
    (hsucc : ∀ m, s (m + 1) = succImage (s m)) : s = upSet := by sorry
