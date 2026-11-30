-- Prove2me | Theorems.hex_7f.hex_89.Thm_Scott1980_Neighborhood_Exercise619_liftMapTok_isStrict
-- name    : Scott1980.Neighborhood.Exercise619.liftMapTok_isStrict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:13.653591+00:00
-- url     : https://prove2.me/theorems/7f894a87-3669-50fd-b737-27df1cc486b9
-- title:
--   Exercise619: lift Map Tok is Strict
-- statement:
--   **`f_⊥` is strict** for *any* `f`: the master `Λ`-bearing input relates only to the master.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L267-L272
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L267-L272

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_e3.hex_10.Def_Scott1980_Neighborhood_Exercise626
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D : NeighborhoodSystem Str}
variable {hD : ∀ X, D.mem X → X.Nonempty}
variable {A B C : ScottSys}

theorem Scott1980.Neighborhood.Exercise619.liftMapTok_isStrict (f : ApproximableMap A.sys B.sys) : IsStrict (liftMapTok f) := by sorry
