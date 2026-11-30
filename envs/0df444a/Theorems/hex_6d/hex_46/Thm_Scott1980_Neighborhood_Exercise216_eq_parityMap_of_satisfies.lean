-- Prove2me | Theorems.hex_6d.hex_46.Thm_Scott1980_Neighborhood_Exercise216_eq_parityMap_of_satisfies
-- name    : Scott1980.Neighborhood.Exercise216.eq_parityMap_of_satisfies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:15:09.273889+00:00
-- url     : https://prove2.me/theorems/6d46e6df-f836-59dc-88e5-b59981270f7f
-- title:
--   Exercise216: eq parity Map of satisfies
-- statement:
--   **Exercise 2.16, second half.** `parityMap` is the *unique* approximable map `B → T`
--   satisfying `f(1x)=true`, `f(01x)=false`, `f(00x)=f(x)`. Every neighbourhood of `B` is a cone
--   (`memB_cone`), so `ApproximableMap.ext` reduces `g = parityMap` to matching relations on cones,
--   which is exactly `key` read through `rel_iff_mem_principal`/`parityMap_rel_cone`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise216.lean#L162-L172
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise216.lean#L162-L172

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_02.hex_57.Def_Scott1980_Neighborhood_Exercise216
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise216
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Exercise216.eq_parityMap_of_satisfies {g : ApproximableMap B Example23.T}
    (hg : SatisfiesParityEquations g) : g = Example23.parityMap := by sorry
