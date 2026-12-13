-- Prove2me | Theorems.hex_c1.hex_77.Thm_Helfgott_typeII_gen_book
-- name    : Helfgott.typeII_gen_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T02:54:18.677898+00:00
-- url     : https://prove2.me/theorems/c177e502-fd5f-5eea-989d-09bd8e3ffe31
-- title:
--   Helfgott.typeII_gen_book
-- statement:
--   General-delta reduction step in [H,(6.40)]: given a pointwise bound for S₂ of the shape (m x/(φ(q) log(W/c)) + q W/(φ(q) log(W/c)))·∑(log p)², the total Type II sum satisfies the explicit bound with the H₂ integral (6.25).

import Mathlib
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2
import Definitions.hex_5c.hex_81.Def_V2T34_TIIDefs3
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2

open Real MeasureTheory

namespace Helfgott

theorem typeII_gen_book {α x : ℝ} {q : ℕ} (hq : 1 ≤ q) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hVU : (V : ℝ) ≤ x / U) {c m : ℝ} (hc1 : 1 ≤ c) (hm : 0 < m)
    (hcV : c * rexp 1 ≤ V)
    (hS2gen : ∀ W ∈ Set.Icc (V : ℝ) (x / U),
      TernaryGoldbach.MinorArcs.S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (m * x / (Nat.totient q * Real.log (W / c)) + q / Nat.totient q * (W / Real.log (W / c))) *
        TernaryGoldbach.MinorArcs.logSqSum (max V (W / 2)) W) :
    ‖typeIIbook α x U V‖ ≤
      4 * x * √(m / (2 * Nat.totient q)) * √((Real.log (x / (U * V)) + Real.log c *
        (Real.log (Real.log (x / U / c)) - Real.log (Real.log (V / c)))) *
        (0.15107 * Real.log (x / (U * V)) + 0.0231 +
          2 * TernaryGoldbach.MinorArcs.zeta3 * √(x / V) / U)) +
      4 * √(TernaryGoldbach.MinorArcs.kap1 x U V * q * x / (2 * Nat.totient q)) *
        (2 * √(x / U) + √(Real.log c) *
        (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) +
      8 * 1.4262 * x * √(TernaryGoldbach.MinorArcs.kap1 x U V * (1 / 2 + 1 / U)) / √V := by sorry

end Helfgott
