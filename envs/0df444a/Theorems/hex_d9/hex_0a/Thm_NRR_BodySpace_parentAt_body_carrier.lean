-- Prove2me | Theorems.hex_d9.hex_0a.Thm_NRR_BodySpace_parentAt_body_carrier
-- name    : NRR.BodySpace.parentAt_body_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:44:04.361773+00:00
-- url     : https://prove2.me/theorems/d90acbdd-0d30-5049-a0a1-43044d05260b
-- title:
--   Body Space: parent At body carrier
-- statement:
--   The Body Space construction uses the parent At body carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/FullBody.lean#L20-L23
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/FullBody.lean#L20-L23

import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_7c.hex_3c.Def_NRR_BodySpace_FullBody
set_option autoImplicit true
open NRR
open Geometry
open NRR.BodySpace

theorem NRR.BodySpace.parentAt_body_carrier
    (K : Geometry.ConvexBody Plane) {A : ℝ} (hAK : A ≤ K.area) :
    ((parentAt K hAK).body : Set Plane) = (K : Set Plane) := by sorry

attribute [defeq] NRR.BodySpace.parentAt_body_carrier
