-- Prove2me | Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
-- name    : NRR.Geometry.ConvexBody.isCompact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:32:42.308162+00:00
-- url     : https://prove2.me/theorems/66498d1d-56af-45ad-b06f-e6aaa3f6ab3e
-- title:
--   Convex Body: is Compact
-- statement:
--   The carrier of a convex body is compact.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L85-L85
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L85-L85

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.isCompact (K : ConvexBody E) : IsCompact (K : Set E) := by sorry
