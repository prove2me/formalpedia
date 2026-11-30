-- Prove2me | Theorems.hex_80.hex_03.Thm_Scott1980_Neighborhood_Example62Regular_treeLang_eq_pos
-- name    : Scott1980.Neighborhood.Example62Regular.treeLang_eq_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:57.351366+00:00
-- url     : https://prove2.me/theorems/80030366-738c-48f8-99cd-5f98df51f6b7
-- title:
--   Example62 Regular: tree Lang eq pos
-- statement:
--   `L_a` is genuinely `{σ ∣ pos(aσ) = true}` as Scott writes it.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L93-L94
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L93-L94

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}

theorem Scott1980.Neighborhood.Example62Regular.treeLang_eq_pos (a : Tree n) : treeLang a = {σ | pos (select a σ) = true} := by sorry
