-- Prove2me | Theorems.hex_d1.hex_ce.Thm_Helfgott_typeII_640_book_free
-- name    : Helfgott.typeII_640_book_free
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T00:55:22.623849+00:00
-- url     : https://prove2.me/theorems/d1cebbe3-3904-5d3f-9e0a-4c03b87a73a8
-- title:
--   Helfgott.typeII_640_book (gamma-free clone)
-- statement:
--   Gamma-free clone of typeII_640_book, identical statement using TypeIDefs2_free.
-- source:
--   Clone of Helfgott.typeII_640_book

import Mathlib
import Definitions.hex_fd.hex_6c.Def_V2T30_TIIDefs
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2
import Definitions.hex_53.hex_b6.Def_TGRZ_TG17b_Zeta3

open Real

namespace Helfgott

theorem typeII_640_book_free {α x δ Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (h2α : 2 * α = a / q + δ / x + k) (hδQ : |δ / x| ≤ 1 / (q * Q)) (hδ8 : 8 ≤ |δ|) (hx : 0 < x)
    (hQx : x ≤ Q ^ 2) {U V : ℕ} (hU : 1 ≤ U) (hV : (2000000 : ℝ) ≤ V) (hVU : (V : ℝ) ≤ x / U)
    (hcV : |δ| * q * (1 + x / (2 * U * Q)) / 4 * rexp 1 ≤ V) :
    let c := |δ| * q * (1 + x / (2 * U * Q)) / 4
    ‖typeIIbook α x U V‖ ≤
      2 * x / √(|δ| * Nat.totient q) * √((Real.log (x / (U * V)) + Real.log c *
        (Real.log (Real.log (x / U / c)) - Real.log (Real.log (V / c)))) *
        (0.60428 * Real.log (x / (U * V)) + 0.0924 + 8 * TernaryGoldbach.MinorArcs.zeta3 * √(x / V) / U)) +
      4 * √(TernaryGoldbach.MinorArcs.kap1 x U V * q * x / (2 * Nat.totient q)) *
        (2 * √(x / U) + √(Real.log c) *
        (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) +
      8 * 1.4262 * x * √(TernaryGoldbach.MinorArcs.kap1 x U V * (1 / 2 + 1 / U)) / √V := by sorry

end Helfgott
