-- Prove2me | Theorems.hex_67.hex_ab.Thm_Scott1980_Neighborhood_continuousOnMaps_id
-- name    : Scott1980.Neighborhood.continuousOnMaps_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:04:14.560949+00:00
-- url     : https://prove2.me/theorems/67ab77b1-fbdd-5597-8540-b202e0c9518f
-- title:
--   Neighborhood: continuous On Maps id
-- statement:
--   **The identity functor is continuous on maps** — the basic witness that Definition 6.8 is
--   satisfiable. The representing approximable map is the identity on `(D →⊥ E)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition68.lean#L111-L115
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition68.lean#L111-L115

import Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_38.hex_aa.Def_Scott1980_Neighborhood_Definition68
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe u

theorem Scott1980.Neighborhood.continuousOnMaps_id : ContinuousOnMaps (idEndofunctor DomainObj) := by sorry
