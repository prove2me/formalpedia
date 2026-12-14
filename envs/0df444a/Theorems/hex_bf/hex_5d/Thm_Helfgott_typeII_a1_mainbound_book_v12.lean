-- Prove2me | Theorems.hex_bf.hex_5d.Thm_Helfgott_typeII_a1_mainbound_book_v12
-- name    : Helfgott.typeII_a1_mainbound_book_v12
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T09:22:56.152132+00:00
-- url     : https://prove2.me/theorems/bf5d434c-4816-5c21-b1cb-8c877b2ae18c
-- title:
--   a1 mainbound V12
-- statement:
--   a1 mainbound on V12.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12
open MeasureTheory
open Real
open scoped BigOperators Classical
open TernaryGoldbach.MinorArcs

namespace Helfgott

theorem typeII_a1_mainbound_book_v12 (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hqa : z ^ (1 / 3 : ℝ) / 6 < (q : ℝ))
    (h16 : 16 * (q : ℝ) ≤ z / (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)) :
    ‖typeII α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3))‖ ≤
      (√(12 * a1F0 (Real.log (z ^ (1 / 3 : ℝ))) * a1X0 (Real.log (z ^ (1 / 3 : ℝ))) * a1B0 (Real.log (z ^ (1 / 3 : ℝ)))) + a1SEC (Real.log (z ^ (1 / 3 : ℝ)))) * ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by sorry

end Helfgott
