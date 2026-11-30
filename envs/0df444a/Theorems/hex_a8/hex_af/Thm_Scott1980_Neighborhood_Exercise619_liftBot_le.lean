-- Prove2me | Theorems.hex_a8.hex_af.Thm_Scott1980_Neighborhood_Exercise619_liftBot_le
-- name    : Scott1980.Neighborhood.Exercise619.liftBot_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:03.817159+00:00
-- url     : https://prove2.me/theorems/a8af0351-15ff-558e-bee3-01650400fb65
-- title:
--   Exercise619: lift Bot le
-- statement:
--   `liftBot` is the least element of `𝒟_⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L156-L157
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L156-L157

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

theorem Scott1980.Neighborhood.Exercise619.liftBot_le (z : (liftTok D hD).Element) : liftBot D hD ≤ z := by sorry
