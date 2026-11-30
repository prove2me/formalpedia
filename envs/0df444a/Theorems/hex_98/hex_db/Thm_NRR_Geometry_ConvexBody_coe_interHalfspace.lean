-- Prove2me | Theorems.hex_98.hex_db.Thm_NRR_Geometry_ConvexBody_coe_interHalfspace
-- name    : NRR.Geometry.ConvexBody.coe_interHalfspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:19.945953+00:00
-- url     : https://prove2.me/theorems/98db5b36-374a-4e8e-8a43-e526bee0dc00
-- title:
--   Convex Body: coe inter Halfspace
-- statement:
--   The carrier of `interHalfspace` is the set intersection with the public half‑space.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpace.lean#L93-L97
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpace.lean#L93-L97

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.coe_interHalfspace
    (K : ConvexBody Plane) (u : Plane) (c : ℝ)
    (hInt : (interior ((K : Set Plane) ∩ NRR.Halfspace.of u c)).Nonempty) :
    (K.interHalfspace u c hInt : Set Plane) =
      (K : Set Plane) ∩ NRR.Halfspace.of u c := by sorry

attribute [defeq] NRR.Geometry.ConvexBody.coe_interHalfspace
