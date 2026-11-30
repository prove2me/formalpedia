-- Prove2me | Theorems.hex_55.hex_82.Thm_Scott1980_Neighborhood_Example62Regular_mem_treeLang
-- name    : Scott1980.Neighborhood.Example62Regular.mem_treeLang
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:34:39.35689+00:00
-- url     : https://prove2.me/theorems/5582bdc4-e249-46fd-a179-5619a8b6e4b5
-- title:
--   Example62 Regular: mem tree Lang
-- statement:
--   The Example62 Regular construction uses the mem tree Lang property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L90-L90
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L90-L90

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}

theorem Scott1980.Neighborhood.Example62Regular.mem_treeLang {a : Tree n} {σ : List (Fin n)} : σ ∈ treeLang a ↔ a σ = true := by sorry
