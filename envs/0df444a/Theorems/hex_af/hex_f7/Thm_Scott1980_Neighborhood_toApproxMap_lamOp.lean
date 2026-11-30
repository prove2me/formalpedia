-- Prove2me | Theorems.hex_af.hex_f7.Thm_Scott1980_Neighborhood_toApproxMap_lamOp
-- name    : Scott1980.Neighborhood.toApproxMap_lamOp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:55:24.973124+00:00
-- url     : https://prove2.me/theorems/aff72b51-36ce-5ddb-aafe-a4e0bc7c050f
-- title:
--   Neighborhood: to Approx Map lam Op
-- statement:
--   **`lamOp c` recovers `expMap (-) c = lamComb (-) c` at every `a`.** The heart of the
--   continuity argument: unwinding both curry layers (`curryC_toApproxMap`, `toElementMap_curry_apply`
--   twice) and `RMap`'s value formula (`toElementMap_RMap`) against `expMap`'s own value formula
--   (`toApproxMap_toElementMap_expMap`) shows both sides send `φ` to (the element representing)
--   `x ↦ c(φ(a(x)))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825FixedPoint.lean#L183-L195
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825FixedPoint.lean#L183-L195

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
import Definitions.hex_c8.hex_81.Def_Scott1980_Neighborhood_Exercise825Pow
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
import Definitions.hex_5c.hex_f8.Def_Scott1980_Neighborhood_Exercise825Closing
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Definitions.hex_8f.hex_25.Def_Scott1980_Neighborhood_Exercise825FixedPoint
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.toApproxMap_lamOp (c a : ApproximableMap U U) :
    toApproxMap ((lamOp c).toElementMap (toFilter a)) = expMap a c := by sorry
