-- Prove2me | Theorems.hex_a8.hex_8f.Thm_NRR_SolidConvexBody_coe_ofConvexBody
-- name    : NRR.SolidConvexBody.coe_ofConvexBody
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:05.017758+00:00
-- url     : https://prove2.me/theorems/a88f4f0a-9786-4758-8f5b-9d89a1fa56b7
-- title:
--   Solid Convex Body: coe of Convex Body
-- statement:
--   The Solid Convex Body construction uses the coe of Convex Body property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConvexBody.lean#L130-L131
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConvexBody.lean#L130-L131

import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.SolidConvexBody

theorem NRR.SolidConvexBody.coe_ofConvexBody (K : Geometry.ConvexBody Geometry.Plane) :
    (SolidConvexBody.ofConvexBody K).toConvexBody = K := by sorry

attribute [defeq] NRR.SolidConvexBody.coe_ofConvexBody
