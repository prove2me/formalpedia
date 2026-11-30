-- Prove2me | Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
-- name    : NRR.Geometry.ConvexBody.mem_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:32:37.686177+00:00
-- url     : https://prove2.me/theorems/8190bb30-9715-412b-8bb9-65f50ada7dc6
-- title:
--   Convex Body: mem coe
-- statement:
--   The Convex Body construction uses the mem coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L78-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L78-L79

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.mem_coe (K : ConvexBody E) (x : E) :
    x ∈ (K : Set E) ↔ x ∈ K := by sorry
