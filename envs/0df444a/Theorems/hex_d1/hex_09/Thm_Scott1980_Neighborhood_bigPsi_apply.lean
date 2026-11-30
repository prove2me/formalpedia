-- Prove2me | Theorems.hex_d1.hex_09.Thm_Scott1980_Neighborhood_bigPsi_apply
-- name    : Scott1980.Neighborhood.bigPsi_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:56:18.500728+00:00
-- url     : https://prove2.me/theorems/d1090a70-0a0b-5aae-b65e-b078b7b95358
-- title:
--   Neighborhood: big Psi apply
-- statement:
--   **Exercise 4.9 (Scott 1981, PRG-19).** The defining equation `Ψ(θ)(f) = f(θ(f))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise409.lean#L53-L58
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise409.lean#L53-L58

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_4c.hex_fa.Def_Scott1980_Neighborhood_Exercise409
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*}

theorem Scott1980.Neighborhood.bigPsi_apply (V : NeighborhoodSystem α)
    (θ : (funSpace (funSpace V V) V).Element) (f : (funSpace V V).Element) :
    (toApproxMap ((bigPsi V).toElementMap θ)).toElementMap f
      = (toApproxMap f).toElementMap ((toApproxMap θ).toElementMap f) := by sorry
