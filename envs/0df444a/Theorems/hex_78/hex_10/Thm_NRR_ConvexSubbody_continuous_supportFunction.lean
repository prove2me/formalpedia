-- Prove2me | Theorems.hex_78.hex_10.Thm_NRR_ConvexSubbody_continuous_supportFunction
-- name    : NRR.ConvexSubbody.continuous_supportFunction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:45:34.009626+00:00
-- url     : https://prove2.me/theorems/7810debe-c078-5abc-ac0c-759cc6f291bc
-- title:
--   Convex Subbody: continuous support Function
-- statement:
--   **Joint support continuity.** The map `(C, u) ↦ h_C(u)` is continuous on
--   `ConvexSubbody K × Plane`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L235-L276
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L235-L276

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_e7.hex_d9.Thm_NRR_Geometry_ConvexBody_continuous_supportFunction

set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.continuous_supportFunction :
    Continuous fun z : ConvexSubbody K × Plane => z.1.supportFunction z.2 := by sorry
