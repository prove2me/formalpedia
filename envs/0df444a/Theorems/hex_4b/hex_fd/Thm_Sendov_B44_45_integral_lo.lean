-- Prove2me | Theorems.hex_4b.hex_fd.Thm_Sendov_B44_45_integral_lo
-- name    : Sendov.B44_45.integral_lo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:20:34.832333+00:00
-- url     : https://prove2.me/theorems/4bfd2d0b-487e-4336-a9d3-848fa8b12534
-- title:
--   B44 45: integral lo
-- statement:
--   The B44 45 construction uses the integral lo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree44_45.lean#L79-L83
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree44_45.lean#L79-L83

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_35.hex_67.Def_Sendov_FiniteRange_Degree44_45
set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B44_45

theorem Sendov.B44_45.integral_lo (α : ℝ) (hα : 0 ≤ α) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q 44 α t ^ 20)
      = pev Nmomc α / ((Lc : ℝ) * (2 * M 44 * (3 + α)) ^ 20) := by sorry
