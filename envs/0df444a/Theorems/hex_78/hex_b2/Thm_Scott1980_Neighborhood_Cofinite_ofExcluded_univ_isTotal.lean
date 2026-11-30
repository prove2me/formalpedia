-- Prove2me | Theorems.hex_78.hex_b2.Thm_Scott1980_Neighborhood_Cofinite_ofExcluded_univ_isTotal
-- name    : Scott1980.Neighborhood.Cofinite.ofExcluded_univ_isTotal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:44:48.661127+00:00
-- url     : https://prove2.me/theorems/78b2add9-94e7-5adc-896c-93f4523d8765
-- title:
--   Cofinite: of Excluded univ is Total
-- statement:
--   **Exercise 1.16 — the unique total element.** `ofExcluded ℕ` (matching the greatest
--   element `ℕ ∈ 𝒫(ℕ)`) is total: it is `⊑`-maximal.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise116.lean#L157-L158
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise116.lean#L157-L158

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import Definitions.hex_8d.hex_dd.Def_Scott1980_Neighborhood_Exercise116
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Cofinite
open NeighborhoodSystem

theorem Scott1980.Neighborhood.Cofinite.ofExcluded_univ_isTotal : cofiniteSystem.IsTotal (ofExcluded Set.univ) := by sorry
