-- Prove2me | Theorems.hex_ba.hex_1e.Thm_P2M_Scott1980_Neighborhood_ApproximableMap_section__apply_bbf54a99a233
-- name    : P2M_Scott1980_Neighborhood_ApproximableMap_section__apply_bbf54a99a233
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:03:39.972125+00:00
-- url     : https://prove2.me/theorems/ba1e6175-c07b-5156-b5d3-21bcf7ed3474
-- title:
--   P2 M Scott1980 Neighborhood Approximable Map section  apply bbf54a99a233: P2 M Scott1980 Neighborhood Approximable Map section  apply bbf54a99a233
-- statement:
--   The P2 M Scott1980 Neighborhood Approximable Map section  apply bbf54a99a233 construction uses the P2 M Scott1980 Neighborhood Approximable Map section  apply bbf54a99a233 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition54.lean#L50-L52
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition54.lean#L50-L52

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_59.hex_63.Def_Scott1980_Neighborhood_Proposition54
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem P2M_Scott1980_Neighborhood_ApproximableMap_section__apply_bbf54a99a233 (τ : ApproximableMap (prod V V) V) (x y : V.Element) :
    (section₂ τ x).toElementMap y = τ.toElementMap (pair x y) := by sorry

alias «Scott1980».«Neighborhood».«ApproximableMap».«section₂_apply» := P2M_Scott1980_Neighborhood_ApproximableMap_section__apply_bbf54a99a233
