-- Prove2me | Theorems.hex_72.hex_be.Thm_Scott1980_Neighborhood_Example62Regular_treeLang_select
-- name    : Scott1980.Neighborhood.Example62Regular.treeLang_select
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:25.353682+00:00
-- url     : https://prove2.me/theorems/72be85f4-cd1f-5cd6-a387-5d396bb7bb79
-- title:
--   Example62 Regular: tree Lang select
-- statement:
--   **The subtree is the left quotient.** `L_{aσ} = σ⁻¹ L_a`: the language of the subtree reached by
--   reading `σ` is exactly the *left quotient* of `L_a` by `σ` (the residual / "state after reading
--   `σ`"). This is the heart of Scott's "`a` is the initial state, `aσ` the state after reading `σ`".
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L99-L102
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L99-L102

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}

theorem Scott1980.Neighborhood.Example62Regular.treeLang_select (a : Tree n) (σ : List (Fin n)) :
    treeLang (select a σ) = (treeLang a).leftQuotient σ := by sorry
