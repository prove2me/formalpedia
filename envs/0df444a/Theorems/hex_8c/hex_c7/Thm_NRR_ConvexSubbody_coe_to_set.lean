-- Prove2me | Theorems.hex_8c.hex_c7.Thm_NRR_ConvexSubbody_coe_to_set
-- name    : NRR.ConvexSubbody.coe_to_set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:17.900824+00:00
-- url     : https://prove2.me/theorems/8cc7acc6-f242-59ee-84d4-b9187f0cfa67
-- title:
--   Convex Subbody: coe to set
-- statement:
--   The Convex Subbody construction uses the coe to set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L57-L59
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L57-L59

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.coe_to_set (C : ConvexSubbody K) :
    (C : Set Plane) = (C.body : Set Plane) := by sorry

attribute [defeq] NRR.ConvexSubbody.coe_to_set
