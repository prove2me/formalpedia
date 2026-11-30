-- Prove2me | Theorems.hex_70.hex_18.Thm_Scott1980_Neighborhood_piDType_monotone
-- name    : Scott1980.Neighborhood.piDType_monotone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:26.176217+00:00
-- url     : https://prove2.me/theorems/7018e4af-035a-57b7-974b-c7634ff0a33e
-- title:
--   Neighborhood: pi DType monotone
-- statement:
--   **`piDType d` is monotone in `s`.** Composite of monotone `toElementMap`s (`d`, `subU`,
--   `jArrow`) followed by monotone `toApproxMap` (`Sub8_6.toApproxMap_monotone`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L678-L680
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L678-L680

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.piDType_monotone (d : ApproximableMap U U) {s s' : U.Element} (h : s ≤ s') :
    piDType d s ≤ piDType d s' := by sorry
