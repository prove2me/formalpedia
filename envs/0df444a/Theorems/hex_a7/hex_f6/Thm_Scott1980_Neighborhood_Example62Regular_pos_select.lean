-- Prove2me | Theorems.hex_a7.hex_f6.Thm_Scott1980_Neighborhood_Example62Regular_pos_select
-- name    : Scott1980.Neighborhood.Example62Regular.pos_select
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:23:17.121919+00:00
-- url     : https://prove2.me/theorems/a7f6ec91-8973-5702-bdd9-ec89f5b95b7f
-- title:
--   Example62 Regular: pos select
-- statement:
--   `pos(aσ) = a σ`: the root label of the subtree at `σ` is the label `a` assigns to node `σ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L77-L78
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L77-L78

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}

theorem Scott1980.Neighborhood.Example62Regular.pos_select (a : Tree n) (σ : List (Fin n)) : pos (select a σ) = a σ := by sorry
