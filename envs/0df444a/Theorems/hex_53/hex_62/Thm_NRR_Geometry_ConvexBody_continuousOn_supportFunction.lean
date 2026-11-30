-- Prove2me | Theorems.hex_53.hex_62.Thm_NRR_Geometry_ConvexBody_continuousOn_supportFunction
-- name    : NRR.Geometry.ConvexBody.continuousOn_supportFunction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:06:04.352395+00:00
-- url     : https://prove2.me/theorems/5362260b-064c-5805-955f-ea2583f7d65a
-- title:
--   Convex Body: continuous On support Function
-- statement:
--   **Continuity on a set.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean#L101-L104
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean#L101-L104

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
set_option autoImplicit true
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.continuousOn_supportFunction
    (K : ConvexBody E) (s : Set E) :
    ContinuousOn (fun u : E => supportFunction K u) s := by sorry
