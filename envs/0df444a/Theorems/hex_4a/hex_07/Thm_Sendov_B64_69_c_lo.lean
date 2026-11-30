-- Prove2me | Theorems.hex_4a.hex_07.Thm_Sendov_B64_69_c_lo
-- name    : Sendov.B64_69.c_lo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:37:37.312214+00:00
-- url     : https://prove2.me/theorems/4a07e26f-137b-5a18-8c11-4785846ca402
-- title:
--   B64 69: c lo
-- statement:
--   The B64 69 construction uses the c lo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree64_69.lean#L38-L43
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree64_69.lean#L38-L43

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_ec.hex_2a.Def_Sendov_FiniteRange_Degree64_69
set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B64_69

theorem Sendov.B64_69.c_lo {α : ℝ} (hα : 0 ≤ α) : c 64 α = (378 + 57 * α - 2 * α ^ 2) / (126 * (3 + α)) := by sorry
