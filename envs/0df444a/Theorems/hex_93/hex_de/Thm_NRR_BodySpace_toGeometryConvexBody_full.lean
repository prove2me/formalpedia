-- Prove2me | Theorems.hex_93.hex_de.Thm_NRR_BodySpace_toGeometryConvexBody_full
-- name    : NRR.BodySpace.toGeometryConvexBody_full
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:44:04.435142+00:00
-- url     : https://prove2.me/theorems/93de65de-64b9-5192-8898-db0b23bf9105
-- title:
--   Body Space: to Geometry Convex Body full
-- statement:
--   The positive-area solid bridge of the full hyperspace point is the original body.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/FullBody.lean#L43-L46
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/FullBody.lean#L43-L46

import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_7c.hex_3c.Def_NRR_BodySpace_FullBody
set_option autoImplicit true
open NRR
open Geometry
open NRR.BodySpace

theorem NRR.BodySpace.toGeometryConvexBody_full
    (K : Geometry.ConvexBody Plane) (hK : 0 < K.area) :
    (full K).toGeometryConvexBody hK = K := by sorry
