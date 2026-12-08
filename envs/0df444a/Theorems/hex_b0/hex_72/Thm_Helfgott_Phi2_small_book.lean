-- Prove2me | Theorems.hex_b0.hex_72.Thm_Helfgott_Phi2_small_book
-- name    : Helfgott.Phi2_small_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T11:11:03.187983+00:00
-- url     : https://prove2.me/theorems/b072b870-3e5b-5982-9012-394c05439099
-- title:
--   Leaf premise for prop_12_2_4_book: Phi2_small
-- statement:
--   Direct premise of Helfgott Prop 12.2.4 (book normalisation), from LSQuot sources: Phi2_small.
-- source:
--   calr3/ternary-goldbach MinorArcs, theorem Phi2_small.

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem Phi2_small_book {q n : ℕ} (hq1 : 1 ≤ q) (hq : q < 22000000000) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    Phi2 q n (max (Real.log q) (Real.log (1e5 / ((n : ℝ) + 1)))) ≤ 0 := by sorry

end Helfgott
