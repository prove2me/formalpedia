-- Prove2me | Theorems.hex_af.hex_2a.Thm_Scott1980_Neighborhood_Example15_consistent_iff_inter_nonempty
-- name    : Scott1980.Neighborhood.Example15.consistent_iff_inter_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:37:20.49225+00:00
-- url     : https://prove2.me/theorems/af2a3df6-619d-597d-9b9f-6ca5cb0b0ecc
-- title:
--   Example15: consistent iff inter nonempty
-- statement:
--   **Factoid 1.5a (Scott 1981, PRG-19).** In Example 1.5, "sets are consistent in `𝒟` iff they
--   have a non-empty intersection": a finite prefix `X₀, …, Xₙ₋₁` is consistent exactly when its
--   intersection `⋂_{i<n} Xᵢ` is non-empty.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example15.lean#L84-L91
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example15.lean#L84-L91

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
import Definitions.hex_72.hex_82.Def_Scott1980_Neighborhood_Example15
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example15
open NeighborhoodSystem

theorem Scott1980.Neighborhood.Example15.consistent_iff_inter_nonempty (X : ℕ → Set Token) (n : ℕ) :
    neighborhoodSystem.Consistent X n ↔ (neighborhoodSystem.interUpTo X n).Nonempty := by sorry
