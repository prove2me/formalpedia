-- Prove2me | Theorems.hex_84.hex_d8.Thm_Helfgott_typeII_637_book_free
-- name    : Helfgott.typeII_637_book_free
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T00:55:21.619273+00:00
-- url     : https://prove2.me/theorems/84d895ad-78b2-5829-98be-2f102279cdb7
-- title:
--   Helfgott.typeII_637_book (gamma-free clone)
-- statement:
--   Gamma-free clone of typeII_637_book, identical statement using TypeIDefs2_free.
-- source:
--   Clone of Helfgott.typeII_637_book

import Mathlib
import Definitions.hex_fd.hex_6c.Def_V2T30_TIIDefs
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2
import Definitions.hex_53.hex_b6.Def_TGRZ_TG17b_Zeta3

open Real

namespace Helfgott

theorem typeII_637_book_free {α x Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hVU : (V : ℝ) ≤ x / U) (hQ : 3.5 * (x / U) ≤ Q)
    (hqV : 2 * rexp 1 * q ≤ V) :
    ‖typeIIbook α x U V‖ ≤
      x / √(2 * Nat.totient q) * √((Real.log (x / (U * V)) + Real.log (2 * q) *
        (Real.log (Real.log (x / U / (2 * q))) - Real.log (Real.log (V / (2 * q))))) *
        (0.60428 * Real.log (x / (U * V)) + 0.0924 + 8 * TernaryGoldbach.MinorArcs.zeta3 * √(x / V) / U)) +
      4 * √(TernaryGoldbach.MinorArcs.kap1 x U V * q * x / (2 * Nat.totient q)) *
        (2 * √(x / U) + √(Real.log (2 * q)) *
        (2 * rexp 1 * √(2 * q) + 4 * √(x / U / Real.log (x / U / (2 * q))))) +
      8 * 1.4262 * x * √(TernaryGoldbach.MinorArcs.kap1 x U V * (1 / 2 + 1 / U)) / √V := by sorry

end Helfgott
