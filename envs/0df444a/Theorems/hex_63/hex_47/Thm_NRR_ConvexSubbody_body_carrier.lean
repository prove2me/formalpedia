-- Prove2me | Theorems.hex_63.hex_47.Thm_NRR_ConvexSubbody_body_carrier
-- name    : NRR.ConvexSubbody.body_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:50.736987+00:00
-- url     : https://prove2.me/theorems/634755ef-a278-4b94-a4e4-adc3e633f55e
-- title:
--   Convex Subbody: body carrier
-- statement:
--   The Convex Subbody construction uses the body carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L53-L55
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L53-L55

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.body_carrier (C : ConvexSubbody K) :
    (C.body : Set Plane) = (C.1 : Set Plane) := by sorry

attribute [defeq] NRR.ConvexSubbody.body_carrier
