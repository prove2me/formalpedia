-- Prove2me | Theorems.hex_d1.hex_71.Thm_NRR_ConvexSubbody_ext
-- name    : NRR.ConvexSubbody.ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:00:29.511053+00:00
-- url     : https://prove2.me/theorems/d1710194-4048-43ad-b287-83bf56291a1d
-- title:
--   Convex Subbody: ext
-- statement:
--   **Extensionality**: two subbodies with equal carriers are equal.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L87-L90
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L87-L90

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
attribute [local ext] NRR.Geometry.ConvexBody.ext


set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.ext {C D : ConvexSubbody K}
    (h : (C.body : Set Plane) = (D.body : Set Plane)) :
    C = D := by sorry
