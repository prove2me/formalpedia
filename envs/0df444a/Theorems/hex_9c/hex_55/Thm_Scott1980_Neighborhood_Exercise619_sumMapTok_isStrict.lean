-- Prove2me | Theorems.hex_9c.hex_55.Thm_Scott1980_Neighborhood_Exercise619_sumMapTok_isStrict
-- name    : Scott1980.Neighborhood.Exercise619.sumMapTok_isStrict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:46.731243+00:00
-- url     : https://prove2.me/theorems/9c5584b7-97df-562b-acc7-54d3b5838cdd
-- title:
--   Exercise619: sum Map Tok is Strict
-- statement:
--   **`sumMapTok` is strict** for *any* component maps: the master input `Λ` (the only neighbourhood
--   containing the empty string) relates only to the output master.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619PartB.lean#L169-L176
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619PartB.lean#L169-L176

import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619
import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {A₀ A₁ B₀ B₁ C₀ C₁ : ScottSys}

theorem Scott1980.Neighborhood.Exercise619.sumMapTok_isStrict (f₀ : ApproximableMap A₀.sys B₀.sys)
    (f₁ : ApproximableMap A₁.sys B₁.sys) : IsStrict (sumMapTok f₀ f₁) := by sorry
