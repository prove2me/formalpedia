-- Prove2me | Theorems.hex_a7.hex_41.Thm_Scott1980_Neighborhood_Exercise722_prependMap_toElementMap
-- name    : Scott1980.Neighborhood.Exercise722.prependMap_toElementMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:37:20.952144+00:00
-- url     : https://prove2.me/theorems/a741a6c0-8fd2-50f5-a3bb-9f01544451c8
-- title:
--   Exercise722: prepend Map to Element Map
-- statement:
--   `(prependMap σ).toElementMap y = σ · y`: the approximable-map action agrees with Scott's
--   multiplication `mulElem`, using `{σ} ⊆ X` (any valid witness `X` for `emb σ` contains `σ`) to
--   tighten the witness set to `{σ}` without loss.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L318-L327
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L318-L327

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise722.prependMap_toElementMap (σ : List Bool) (y : Ssys.Element) :
    (prependMap σ).toElementMap y = mulElem (emb σ) y := by sorry
