-- Prove2me | Theorems.hex_73.hex_1b.Thm_Scott1980_Neighborhood_Exercise515_mem_kpow_singleton
-- name    : Scott1980.Neighborhood.Exercise515.mem_kpow_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:18.68916+00:00
-- url     : https://prove2.me/theorems/731b7072-5956-5f2a-804f-a32c7ed34cfe
-- title:
--   Exercise515: mem kpow singleton
-- statement:
--   `{e}ⁿ = {eⁿ}` at the membership level (choice-free).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L162-L172
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L162-L172

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]

theorem Scott1980.Neighborhood.Exercise515.mem_kpow_singleton (e s : S) (n : ℕ) : s ∈ kpow ({e} : Set S) n ↔ s = e ^ n := by sorry
