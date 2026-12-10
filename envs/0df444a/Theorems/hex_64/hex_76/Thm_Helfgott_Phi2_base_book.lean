-- Prove2me | Theorems.hex_64.hex_76.Thm_Helfgott_Phi2_base_book
-- name    : Helfgott.Phi2_base_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T11:11:09.766471+00:00
-- url     : https://prove2.me/theorems/6476be75-bccc-51c6-8999-f049bc8e371f
-- title:
--   Leaf premise for prop_12_2_4_book: Phi2_base
-- statement:
--   Direct premise of Helfgott Prop 12.2.4 (book normalisation), from LSQuot sources: Phi2_base.
-- source:
--   calr3/ternary-goldbach MinorArcs, theorem Phi2_base.

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem Phi2_base_book {A n : ℕ} (hA : A ∣ 30030) (hn : 4 ≤ n) : Phi2 A n (Real.log A) ≤ 0 := by sorry

end Helfgott
