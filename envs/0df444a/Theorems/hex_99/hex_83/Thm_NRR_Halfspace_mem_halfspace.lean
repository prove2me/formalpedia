-- Prove2me | Theorems.hex_99.hex_83.Thm_NRR_Halfspace_mem_halfspace
-- name    : NRR.Halfspace.mem_halfspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:41.564887+00:00
-- url     : https://prove2.me/theorems/99834130-bccc-4191-9cf3-7a127e8478f4
-- title:
--   Halfspace: mem halfspace
-- statement:
--   The Halfspace construction uses the mem halfspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpace.lean#L34-L36
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpace.lean#L34-L36

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Halfspace

theorem NRR.Halfspace.mem_halfspace (u x : E2) (c : ℝ) :
    x ∈ Halfspace.of u c ↔ ⟪u, x⟫ ≤ c := by sorry
