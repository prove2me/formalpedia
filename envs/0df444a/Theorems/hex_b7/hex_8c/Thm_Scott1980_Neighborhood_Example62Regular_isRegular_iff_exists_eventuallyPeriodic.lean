-- Prove2me | Theorems.hex_b7.hex_8c.Thm_Scott1980_Neighborhood_Example62Regular_isRegular_iff_exists_eventuallyPeriodic
-- name    : Scott1980.Neighborhood.Example62Regular.isRegular_iff_exists_eventuallyPeriodic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:02.487354+00:00
-- url     : https://prove2.me/theorems/b78c74da-503c-4ec4-a3e4-e9624a94aa52
-- title:
--   Example62 Regular: is Regular iff exists eventually Periodic
-- statement:
--   The inverse half of Scott's claim: **every regular event arises** as the language of an eventually
--   periodic tree. Concretely, take the tree whose root labels record membership in `L`; reading a tape
--   `σ` lands on the residual language `σ⁻¹ L`, of which there are finitely many exactly when `L` is
--   regular.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L134-L145
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L134-L145

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}

theorem Scott1980.Neighborhood.Example62Regular.isRegular_iff_exists_eventuallyPeriodic (L : Language (Fin n)) :
    L.IsRegular ↔ ∃ a : Tree n, EventuallyPeriodic a ∧ treeLang a = L := by sorry
