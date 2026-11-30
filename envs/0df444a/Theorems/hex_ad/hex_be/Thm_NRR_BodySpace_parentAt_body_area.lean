-- Prove2me | Theorems.hex_ad.hex_be.Thm_NRR_BodySpace_parentAt_body_area
-- name    : NRR.BodySpace.parentAt_body_area
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:44:09.538028+00:00
-- url     : https://prove2.me/theorems/adbe5a19-f6c2-5249-af8f-5089287b6a32
-- title:
--   Body Space: parent At body area
-- statement:
--   The Body Space construction uses the parent At body area property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/FullBody.lean#L25-L28
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/FullBody.lean#L25-L28

import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_7c.hex_3c.Def_NRR_BodySpace_FullBody
set_option autoImplicit true
open NRR
open Geometry
open NRR.BodySpace

theorem NRR.BodySpace.parentAt_body_area
    (K : Geometry.ConvexBody Plane) {A : ℝ} (hAK : A ≤ K.area) :
    (parentAt K hAK).body.area = K.area := by sorry

attribute [defeq] NRR.BodySpace.parentAt_body_area
