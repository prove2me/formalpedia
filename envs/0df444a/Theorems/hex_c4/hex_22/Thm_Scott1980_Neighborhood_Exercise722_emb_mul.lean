-- Prove2me | Theorems.hex_c4.hex_22.Thm_Scott1980_Neighborhood_Exercise722_emb_mul
-- name    : Scott1980.Neighborhood.Exercise722.emb_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:54.846822+00:00
-- url     : https://prove2.me/theorems/c422438c-ad19-4453-86f3-acc22e2ef7aa
-- title:
--   Exercise722: emb mul
-- statement:
--   **Exercise 7.22 (homomorphism part): `emb` is a semigroup homomorphism**,
--   `emb (σ ++ τ) = emb σ · emb τ`. Forward: from `σ ++ τ ∈ Z`, the witnesses `X = {σ}`, `Y = {τ}` give
--   `{σ}{τ} = {σ ++ τ} ⊆ Z`. Converse: if `{σ}` ∈ `emb σ`, `{τ}` ∈ `emb τ` with `XY ⊆ Z` then
--   `σ ++ τ ∈ XY ⊆ Z`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L268-L279
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L268-L279

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise722.emb_mul (σ τ : List Bool) : emb (σ ++ τ) = mulElem (emb σ) (emb τ) := by sorry
