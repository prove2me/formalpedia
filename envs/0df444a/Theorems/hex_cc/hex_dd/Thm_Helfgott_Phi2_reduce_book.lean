-- Prove2me | Theorems.hex_cc.hex_dd.Thm_Helfgott_Phi2_reduce_book
-- name    : Helfgott.Phi2_reduce_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T11:11:04.596885+00:00
-- url     : https://prove2.me/theorems/ccddf227-d45d-5ee5-ae9d-7fa920e8db1e
-- title:
--   Leaf premise for prop_12_2_4_book: Phi2_reduce
-- statement:
--   Direct premise of Helfgott Prop 12.2.4 (book normalisation), from LSQuot sources: Phi2_reduce.
-- source:
--   calr3/ternary-goldbach MinorArcs, theorem Phi2_reduce.

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem Phi2_reduce_book {n : ℕ} (hn : 1 ≤ n) (base : ∀ A, A ∣ 30030 → Phi2 A n (Real.log A) ≤ 0) :
    ∀ q, 1 ≤ q → q < 22000000000 → Phi2 q n (Real.log q) ≤ 0 := by sorry

end Helfgott
