-- Prove2me | Theorems.hex_98.hex_96.Thm_Scott1980_Neighborhood_ApproximableMap_comp_fixElement_isFixed
-- name    : Scott1980.Neighborhood.ApproximableMap.comp_fixElement_isFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:05:54.295481+00:00
-- url     : https://prove2.me/theorems/98966b3a-fa33-50eb-83ee-a78c17563e1f
-- title:
--   Approximable Map: comp fix Element is Fixed
-- statement:
--   `f(fix(g ∘ f))` is a fixed point of `f ∘ g`:
--   `(f ∘ g)(f(fix(g∘f))) = f((g∘f)(fix(g∘f))) = f(fix(g∘f))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise420.lean#L38-L46
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise420.lean#L38-L46

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_a5.hex_ee.Def_Scott1980_Neighborhood_Exercise420
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.comp_fixElement_isFixed (f g : ApproximableMap V V) :
    (f.comp g).toElementMap (f.toElementMap (g.comp f).fixElement)
      = f.toElementMap (g.comp f).fixElement := by sorry
