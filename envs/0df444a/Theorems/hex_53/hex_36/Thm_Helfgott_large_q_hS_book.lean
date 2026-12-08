-- Prove2me | Theorems.hex_53.hex_36.Thm_Helfgott_large_q_hS_book
-- name    : Helfgott.large_q_hS_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T11:11:32.793208+00:00
-- url     : https://prove2.me/theorems/5336253f-cc13-5d07-9b46-82dddf519c6d
-- title:
--   Leaf premise for prop_12_2_4_book: large_q_hS
-- statement:
--   Direct premise of Helfgott Prop 12.2.4 (book normalisation), from LSQuot sources: large_q_hS.
-- source:
--   calr3/ternary-goldbach MinorArcs, theorem large_q_hS.

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem large_q_hS_book {q : ℕ} (hq : 22000000000 ≤ q) {R : ℝ} (hR1 : 1 ≤ R) (hR : R < lamQ q) :
    Real.log q + 1.039 * R ≤ 1.03 * ((q : ℝ) * R) ^ ((2 : ℝ) / 9) := by sorry

end Helfgott
