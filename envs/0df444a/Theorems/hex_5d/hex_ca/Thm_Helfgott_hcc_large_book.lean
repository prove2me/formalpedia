-- Prove2me | Theorems.hex_5d.hex_ca.Thm_Helfgott_hcc_large_book
-- name    : Helfgott.hcc_large_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T11:11:10.720044+00:00
-- url     : https://prove2.me/theorems/5dcaafe0-c3b0-5a9d-8815-e0893f4154f7
-- title:
--   Leaf premise for prop_12_2_4_book: hcc_large
-- statement:
--   Direct premise of Helfgott Prop 12.2.4 (book normalisation), from LSQuot sources: hcc_large.
-- source:
--   calr3/ternary-goldbach MinorArcs, theorem hcc_large.

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem hcc_large_book {q : ℕ} (hq : 22000000000 ≤ q) :
    Real.exp Real.eulerMascheroniConstant * Real.log 1.03 +
      2.50637 / Real.log (Real.log q) ≤ 0.86 := by sorry

end Helfgott
