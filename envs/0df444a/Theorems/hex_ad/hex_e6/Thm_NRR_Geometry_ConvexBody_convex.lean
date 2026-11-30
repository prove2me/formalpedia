-- Prove2me | Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex
-- name    : NRR.Geometry.ConvexBody.convex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:32:41.646166+00:00
-- url     : https://prove2.me/theorems/ade62767-321f-4b36-8385-d70d03e23220
-- title:
--   Convex Body: convex
-- statement:
--   The carrier of a convex body is convex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L82-L82
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L82-L82

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.convex (K : ConvexBody E) : Convex ℝ (K : Set E) := by sorry
