-- Prove2me | Theorems.hex_a3.hex_2d.Thm_Scott1980_Neighborhood_unionMap_rel_fin
-- name    : Scott1980.Neighborhood.unionMap_rel_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:26:07.058103+00:00
-- url     : https://prove2.me/theorems/a32d43d6-9fbf-54a7-a092-3c18b61e2ea2
-- title:
--   Neighborhood: union Map rel fin
-- statement:
--   **Exercise 7.20 — Scott's displayed formula.** On generators (nested finite lists of down-sets)
--   `(union).rel (⋃_{l∈LS} ↓_{ℙD}(⋃_{X∈l} ↓X)) (⋃_{Y∈LY} ↓Y) ↔ ∀ l ∈ LS, ∀ X ∈ l, ∃ Y ∈ LY, X ⊆ Y`,
--   exactly Scott's `∀ i<n ∀ j<m_i ∃ k<q. X_{ij} ⊆ Y_k`. (`→` reads off the generators `X_{ij}`; `←`
--   extends to all members by downward closure at both levels and `⊆`-monotonicity of the target.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise720.lean#L124-L155
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise720.lean#L124-L155

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
import Definitions.hex_f9.hex_cf.Def_Scott1980_Neighborhood_Exercise720
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*}

theorem Scott1980.Neighborhood.unionMap_rel_fin (V : NeighborhoodSystem α) {LS : List (List (Set α))} {LY : List (Set α)}
    (hLS : ∀ l ∈ LS, ∀ X ∈ l, V.mem X) (hLY : ∀ Y ∈ LY, V.mem Y) :
    (unionMap V).rel (⋃ l ∈ LS, V.PowerDomain.upSet (⋃ X ∈ l, V.upSet X)) (⋃ Y ∈ LY, V.upSet Y)
      ↔ ∀ l ∈ LS, ∀ X ∈ l, ∃ Y ∈ LY, X ⊆ Y := by sorry
