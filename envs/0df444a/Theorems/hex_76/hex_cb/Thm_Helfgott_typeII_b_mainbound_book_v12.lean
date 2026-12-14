-- Prove2me | Theorems.hex_76.hex_cb.Thm_Helfgott_typeII_b_mainbound_book_v12
-- name    : Helfgott.typeII_b_mainbound_book_v12
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T09:24:32.286742+00:00
-- url     : https://prove2.me/theorems/76cb2fff-4248-5f35-8ecc-63371b6d3ad3
-- title:
--   b mainbound V12
-- statement:
--   b mainbound on V12.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12
open MeasureTheory
open Real
open scoped BigOperators Classical
open TernaryGoldbach.MinorArcs

namespace Helfgott

theorem typeII_b_mainbound_book_v12 (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcaseB : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ)) :
    ‖typeII α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3))‖ ≤
      (√(12 * a1F0 (Real.log (z ^ (1 / 3 : ℝ))) * bX0 (Real.log (z ^ (1 / 3 : ℝ))) * bB0 (Real.log (z ^ (1 / 3 : ℝ)))) + bSEC (Real.log (z ^ (1 / 3 : ℝ)))) * ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by sorry

end Helfgott
