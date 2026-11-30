-- Prove2me | Theorems.hex_b6.hex_6a.Thm_Scott1980_Neighborhood_Exercise516_prodMap_ext
-- name    : Scott1980.Neighborhood.Exercise516.prodMap_ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:08:38.295973+00:00
-- url     : https://prove2.me/theorems/b66a2506-ccdb-56bb-adc7-05d5eb5b44fc
-- title:
--   Exercise516: prod Map ext
-- statement:
--   Two maps `C × C → C` agree as soon as they agree on every pair of finite elements.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L464-L477
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L464-L477

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise516.prodMap_ext {f g : ApproximableMap (prod C C) C}
    (h : ∀ b₀ σ b₁ τ, f.toElementMap (pair (shapeElem b₀ σ) (shapeElem b₁ τ))
      = g.toElementMap (pair (shapeElem b₀ σ) (shapeElem b₁ τ))) : f = g := by sorry
