-- Prove2me | Theorems.hex_9f.hex_a9.Thm_Helfgott_log_Q1_ge_book
-- name    : Helfgott.log_Q1_ge_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T11:11:33.709486+00:00
-- url     : https://prove2.me/theorems/9fa9310a-5ab3-56c0-8a50-1a0f6eaefe60
-- title:
--   Leaf premise for prop_12_2_4_book: log_Q1_ge
-- statement:
--   Direct premise of Helfgott Prop 12.2.4 (book normalisation), from LSQuot sources: log_Q1_ge.
-- source:
--   calr3/ternary-goldbach MinorArcs, theorem log_Q1_ge.

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem log_Q1_ge_book : 23.8143 ≤ Real.log (22000000000 : ℝ) := by sorry

end Helfgott
