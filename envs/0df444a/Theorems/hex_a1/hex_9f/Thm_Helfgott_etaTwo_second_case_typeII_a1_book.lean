-- Prove2me | Theorems.hex_a1.hex_9f.Thm_Helfgott_etaTwo_second_case_typeII_a1_book
-- name    : Helfgott.etaTwo_second_case_typeII_a1_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-13T04:47:35.841972+00:00
-- url     : https://prove2.me/theorems/a19f6ac5-c685-535e-94e9-555bf269208e
-- title:
--   Case (a) with 16q <= z/U2: Type II bound (a1 certificate + a1_numeric).
-- statement:
--   Case (a) with 16q <= z/U2: Type II bound (a1 certificate + a1_numeric). Under the second-case approximation hypotheses, with T = z^(1/3), L = log T, the Type II sum satisfies ||S_II|| <= 1.413 L sqrt L T^2 sqrt T.
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; ternary-goldbach MinorArcs/SecondFinal.lean typeII_second.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_typeII_a1_book (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hqa : z ^ (1 / 3 : ℝ) / 6 < (q : ℝ))
    (h16 : 16 * (q : ℝ) ≤ z / (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)) :
    ‖typeII α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3))‖ ≤
      1.413 * (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) *
        ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by sorry

end Helfgott
