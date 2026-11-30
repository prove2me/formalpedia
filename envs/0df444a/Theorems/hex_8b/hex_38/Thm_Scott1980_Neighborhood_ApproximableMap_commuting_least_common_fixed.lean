-- Prove2me | Theorems.hex_8b.hex_38.Thm_Scott1980_Neighborhood_ApproximableMap_commuting_least_common_fixed
-- name    : Scott1980.Neighborhood.ApproximableMap.commuting_least_common_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:29:11.29636+00:00
-- url     : https://prove2.me/theorems/8b382111-49df-5253-b211-64d80a0041b0
-- title:
--   Approximable Map: commuting least common fixed
-- statement:
--   **Exercise 5.9 (Scott 1981, PRG-19).** Commuting approximable maps have a *least common fixed
--   point* `x = f(x) = g(x)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise509.lean#L48-L83
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise509.lean#L48-L83

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_72.hex_5a.Def_Scott1980_Neighborhood_Exercise509
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.commuting_least_common_fixed {f g : ApproximableMap V V} (hcomm : f.comp g = g.comp f) :
    ∃ x : V.Element, f.toElementMap x = x ∧ g.toElementMap x = x ∧
      ∀ w : V.Element, f.toElementMap w = w → g.toElementMap w = w → x ≤ w := by sorry
