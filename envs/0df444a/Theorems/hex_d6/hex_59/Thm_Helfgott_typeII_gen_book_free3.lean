-- Prove2me | Theorems.hex_d6.hex_59.Thm_Helfgott_typeII_gen_book_free3
-- name    : Helfgott.typeII_gen_book_free3
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T16:28:59.05025+00:00
-- url     : https://prove2.me/theorems/d6592c1b-452f-58e8-baae-f803435eddc8
-- title:
--   Helfgott.typeII_gen_book (gamma-free clone)
-- statement:
--   Gamma-safe clone of Helfgott.typeII_gen_book. The statement is unchanged; only the non-gamma numerical-numerics import is replaced by the gamma-free clone, so the theorem can be imported alongside the gamma numerical module.
-- source:
--   Automated gamma-free clone of Helfgott.typeII_gen_book

import Mathlib
import Definitions.hex_70.hex_57.Def_V2T33_TIIDefs2_free
import Definitions.hex_8d.hex_da.Def_V2T34_TIIDefs3_free
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
open Real MeasureTheory

namespace Helfgott

theorem typeII_gen_book_free3 {α x : ℝ} {q : ℕ} (hq : 1 ≤ q) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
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
