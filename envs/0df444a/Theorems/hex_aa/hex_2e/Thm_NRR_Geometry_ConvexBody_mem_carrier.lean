-- Prove2me | Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
-- name    : NRR.Geometry.ConvexBody.mem_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:32:43.104055+00:00
-- url     : https://prove2.me/theorems/aa2e6a78-ef67-4248-b55d-f7fc1aaa63bc
-- title:
--   Convex Body: mem carrier
-- statement:
--   The Convex Body construction uses the mem carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L75-L76
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L75-L76

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.mem_carrier (K : ConvexBody E) (x : E) :
    x ∈ K.carrier ↔ x ∈ (K : Set E) := by sorry
