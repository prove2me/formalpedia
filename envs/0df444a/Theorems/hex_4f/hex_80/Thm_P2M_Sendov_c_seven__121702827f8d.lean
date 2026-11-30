-- Prove2me | Theorems.hex_4f.hex_80.Thm_P2M_Sendov_c_seven__121702827f8d
-- name    : P2M_Sendov_c_seven__121702827f8d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T17:59:32.96927+00:00
-- url     : https://prove2.me/theorems/4f80227e-3ebe-50af-8954-8fc800080ade
-- title:
--   P2 M Sendov c seven  121702827f8d: P2 M Sendov c seven  121702827f8d
-- statement:
--   The P2 M Sendov c seven  121702827f8d construction uses the P2 M Sendov c seven  121702827f8d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree7.lean#L49-L53
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree7.lean#L49-L53

import Definitions.hex_3d.hex_d5.Def_Sendov_FiniteRange_Moments
import Definitions.hex_63.hex_0c.Def_Sendov_FiniteRange_OddBound
import Definitions.hex_1f.hex_55.Def_Sendov_FiniteRange_Degree7
set_option autoImplicit false
open Sendov
open MeasureTheory
variable {α : ℝ}

theorem P2M_Sendov_c_seven__121702827f8d (hα : 0 ≤ α) : c 7 α = (18 - α ^ 2) / (6 * (3 + α)) := by sorry

alias «Sendov».«c_seven'» := P2M_Sendov_c_seven__121702827f8d
