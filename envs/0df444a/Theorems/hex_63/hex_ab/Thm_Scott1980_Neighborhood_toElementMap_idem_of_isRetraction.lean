-- Prove2me | Theorems.hex_63.hex_ab.Thm_Scott1980_Neighborhood_toElementMap_idem_of_isRetraction
-- name    : Scott1980.Neighborhood.toElementMap_idem_of_isRetraction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:30:52.159623+00:00
-- url     : https://prove2.me/theorems/63ab5611-ec1e-4ee7-958c-ddc6a51b9339
-- title:
--   Neighborhood: to Element Map idem of is Retraction
-- statement:
--   `a ∘ a = a` unwound at the element level: `a(a(x)) = a(x)` for every `x`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L90-L92
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L90-L92

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.toElementMap_idem_of_isRetraction {a : ApproximableMap E E} (ha : IsRetraction a)
    (x : E.Element) : a.toElementMap (a.toElementMap x) = a.toElementMap x := by sorry
