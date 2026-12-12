-- Prove2me | Theorems.hex_71.hex_6e.Thm_Helfgott_integral_G637_le_book
-- name    : Helfgott.integral_G637_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T02:50:37.798368+00:00
-- url     : https://prove2.me/theorems/716e5e8f-4271-59ae-a803-b608d8c5298f
-- title:
--   Helfgott.integral_G637_le_book
-- statement:
--   Integration of the majorant G of [H,(6.20)-(6.37)] over [V,x/U]: integrability, and the explicit bound obtained from (6.25) for the H₂ contribution together with elementary integrals.

import Mathlib
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2

open Real MeasureTheory

namespace Helfgott

theorem integral_G637_le_book {x : ℝ} (hx : 0 < x) {U V : ℕ} {q : ℕ} (hq : 1 ≤ q) (hU : 1 ≤ U)
    (hV : 0 < (V : ℝ)) (hVU : (V : ℝ) ≤ x / U) (hqV : 2 * rexp 1 * q ≤ V) {β : ℝ} (hβ : 0 < β) :
    IntervalIntegrable (TernaryGoldbach.MinorArcs.G637 x U V q β) volume V (x / U) ∧
    ∫ W in (V : ℝ)..x / U, TernaryGoldbach.MinorArcs.G637 x U V q β W ≤
      x / √(8 * Nat.totient q) * β / 2 * (Real.log (x / (U * V)) + Real.log (2 * q) *
        (Real.log (Real.log (x / U / (2 * q))) - Real.log (Real.log (V / (2 * q))))) +
      x / √(8 * Nat.totient q) / (2 * β) *
        (0.15107 * Real.log (x / (U * V)) + 0.0231 +
          2 * TernaryGoldbach.MinorArcs.zeta3 * √(x / V) / U) +
      √(TernaryGoldbach.MinorArcs.kap1 x U V * q * x / (2 * Nat.totient q)) *
        (2 * √(x / U) + √(Real.log (2 * q)) *
        (2 * rexp 1 * √(2 * q) + 4 * √(x / U / Real.log (x / U / (2 * q))))) +
      1.4262 * x * √(TernaryGoldbach.MinorArcs.kap1 x U V * (1 / 2 + 1 / U)) * (2 / √V) := by sorry

end Helfgott
