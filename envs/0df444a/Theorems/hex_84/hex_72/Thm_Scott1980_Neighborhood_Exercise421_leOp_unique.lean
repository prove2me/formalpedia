-- Prove2me | Theorems.hex_84.hex_72.Thm_Scott1980_Neighborhood_Exercise421_leOp_unique
-- name    : Scott1980.Neighborhood.Exercise421.leOp_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:59:16.476543+00:00
-- url     : https://prove2.me/theorems/84724846-f549-56e2-8423-52dbd92798e0
-- title:
--   Exercise421: le Op unique
-- statement:
--   **Exercise 4.21 (Scott 1981, PRG-19).** The order relation `≤` is the **unique** fixed point of
--   Scott's equation: any `u` with `leOp u = u` equals `leRel`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L104-L107
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L104-L107

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414

theorem Scott1980.Neighborhood.Exercise421.leOp_unique {u : Set (ℕ × ℕ)} (hu : leOp u = u) : u = leRel := by sorry
