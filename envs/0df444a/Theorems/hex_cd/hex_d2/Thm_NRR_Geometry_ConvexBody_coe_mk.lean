-- Prove2me | Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
-- name    : NRR.Geometry.ConvexBody.coe_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:32:39.186204+00:00
-- url     : https://prove2.me/theorems/cdd262e8-6a0f-4103-bd12-e98b7cf1a97f
-- title:
--   Convex Body: coe mk
-- statement:
--   The Convex Body construction uses the coe mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L105-L106
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L105-L106

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.coe_mk (s : Set E) (hconv hcomp hint) :
    ((ConvexBody.mk s hconv hcomp hint : ConvexBody E) : Set E) = s := by sorry

attribute [defeq] NRR.Geometry.ConvexBody.coe_mk
