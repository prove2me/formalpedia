-- Prove2me | Theorems.hex_4b.hex_7a.Thm_Scott1980_Neighborhood_NeighborhoodSystem_IsEffectivelyGiven_toS
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.IsEffectivelyGiven.toS
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:21:26.211574+00:00
-- url     : https://prove2.me/theorems/4b7a6055-75d9-5196-8342-4b958d38e046
-- title:
--   Is Effectively Given: to S
-- statement:
--   The Is Effectively Given construction uses the to S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L122-L124
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L122-L124

import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}

theorem Scott1980.Neighborhood.NeighborhoodSystem.IsEffectivelyGiven.toS {V : NeighborhoodSystem α}
    (h : V.IsEffectivelyGiven) : V.IsEffectivelyGivenS := by sorry
