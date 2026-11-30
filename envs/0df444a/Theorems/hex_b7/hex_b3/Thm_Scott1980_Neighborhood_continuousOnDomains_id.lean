-- Prove2me | Theorems.hex_b7.hex_b3.Thm_Scott1980_Neighborhood_continuousOnDomains_id
-- name    : Scott1980.Neighborhood.continuousOnDomains_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:05:00.573154+00:00
-- url     : https://prove2.me/theorems/b7b36942-fb3e-54ed-bd61-14f5e0041736
-- title:
--   Neighborhood: continuous On Domains id
-- statement:
--   The **identity functor is continuous on domains**: `targetFam` reduces to the plain neighbourhood
--   family, so directed-union preservation is exactly the hypothesis `hU` that `U` is the union.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition613.lean#L125-L131
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition613.lean#L125-L131

import Definitions.hex_38.hex_aa.Def_Scott1980_Neighborhood_Definition68
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe w

theorem Scott1980.Neighborhood.continuousOnDomains_id : ContinuousOnDomains (idEndofunctor DomainObj.{w}) := by sorry
