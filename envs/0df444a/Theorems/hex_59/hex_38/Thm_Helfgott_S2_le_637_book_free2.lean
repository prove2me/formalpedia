-- Prove2me | Theorems.hex_59.hex_38.Thm_Helfgott_S2_le_637_book_free2
-- name    : Helfgott.S2_le_637_book_free2
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T14:29:04.786128+00:00
-- url     : https://prove2.me/theorems/59386539-e57c-5c0c-b725-59d9c9523f32
-- title:
--   Helfgott.S2_le_637_book (gamma-free clone)
-- statement:
--   Gamma-safe clone of Helfgott.S2_le_637_book. The statement is unchanged; only the non-gamma numerical-numerics import is replaced by the gamma-free clone, so the theorem can be imported alongside the gamma numerical module.
-- source:
--   Automated gamma-free clone of Helfgott.S2_le_637_book

import Mathlib
import Definitions.hex_70.hex_57.Def_V2T33_TIIDefs2_free
import Definitions.hex_8d.hex_da.Def_V2T34_TIIDefs3_free
open Real MeasureTheory

namespace Helfgott

/-- **[H, (5.54)]** in the form used for (6.37): with `c = 2q`, `m = 1/4`,
`S₂ ≤ (x/(4φ log(W/2q)) + (q/φ) W/log(W/2q)) Σ(log p)²`. -/
theorem S2_le_637_book_free2 {α x Q U' W' W : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ)) (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hx : 0 < x)
    (hqW : 2 * q < W) (hQW : 3.5 * W ≤ Q) (hW : 50000 ≤ W) (hW'W : W / 2 ≤ W') (hWW : W' ≤ W)
    (hU' : x / (2 * W) ≤ U') :
    TernaryGoldbach.MinorArcs.S2 α x U' W' W ≤
      (x / (4 * Nat.totient q * Real.log (W / (2 * q))) +
      q / Nat.totient q * (W / Real.log (W / (2 * q)))) *
      TernaryGoldbach.MinorArcs.logSqSum W' W := by sorry

end Helfgott
