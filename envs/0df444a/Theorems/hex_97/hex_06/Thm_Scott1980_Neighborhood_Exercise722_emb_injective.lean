-- Prove2me | Theorems.hex_97.hex_06.Thm_Scott1980_Neighborhood_Exercise722_emb_injective
-- name    : Scott1980.Neighborhood.Exercise722.emb_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:33.705236+00:00
-- url     : https://prove2.me/theorems/97063d83-e2c9-5cbb-8fec-fdaefc4699f5
-- title:
--   Exercise722: emb injective
-- statement:
--   The embedding is **injective**: distinct words give distinct elements of `|S|`. (If
--   `emb σ = emb τ` then `emb τ` contains `{σ}`, forcing `τ = σ`.) So `Σ` genuinely *embeds* into `|S|`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L283-L286
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L283-L286

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise722.emb_injective : Function.Injective emb := by sorry
