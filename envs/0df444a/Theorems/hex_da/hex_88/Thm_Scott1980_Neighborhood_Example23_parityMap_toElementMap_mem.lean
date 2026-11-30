-- Prove2me | Theorems.hex_da.hex_88.Thm_Scott1980_Neighborhood_Example23_parityMap_toElementMap_mem
-- name    : Scott1980.Neighborhood.Example23.parityMap_toElementMap_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:13:33.943171+00:00
-- url     : https://prove2.me/theorems/da88f78e-17a2-553e-8aaa-a229a489803d
-- title:
--   Example23: parity Map to Element Map mem
-- statement:
--   **`parityMap`'s elementwise value, read off cone-by-cone.** `f(x).mem Y` iff *some* cone
--   `σΣ* ∈ x` already witnesses `Y ∈ valElt(scan σ)` — every neighbourhood of `x` is a cone
--   (`Element.sub`), and `parityMap`'s relation is exactly `parityMap_rel_cone`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example23.lean#L176-L183
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example23.lean#L176-L183

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example23
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example23.parityMap_toElementMap_mem (x : B.Element) (Y : Set Example12.Token) :
    (parityMap.toElementMap x).mem Y ↔ ∃ τ, x.mem (cone τ) ∧ (valElt (scan τ)).mem Y := by sorry
