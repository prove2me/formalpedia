-- Prove2me | Theorems.hex_9f.hex_5c.Thm_Helfgott_lemma_5_2_3_b_book_free
-- name    : Helfgott.lemma_5_2_3_b_book_free
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T14:25:09.479143+00:00
-- url     : https://prove2.me/theorems/9f5cd79c-d634-50d2-b746-5a5b505e4862
-- title:
--   Helfgott.lemma_5_2_3_b_book (gamma-free clone)
-- statement:
--   Gamma-safe clone of Helfgott.lemma_5_2_3_b_book. The statement is unchanged; only the non-gamma numerical-numerics import is replaced by the gamma-free clone, so the theorem can be imported alongside the gamma numerical module.
-- source:
--   Automated gamma-free clone of Helfgott.lemma_5_2_3_b_book

import Mathlib
import Definitions.hex_70.hex_57.Def_V2T33_TIIDefs2_free
import Definitions.hex_8d.hex_da.Def_V2T34_TIIDefs3_free
open Real MeasureTheory

namespace Helfgott

/-- **[H, Lemma 5.2.3(b)]**: on blocks of `2q` consecutive integers, the weighted second moment of
`S(αm)` is at most `⌈(A₁−A₀)/2q⌉·(q/φ)·(W/log(W/2q))·Σ(log p)²`. -/
theorem lemma_5_2_3_b_book_free {α Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) {W' W : ℝ} (hqW : 2 * q < W) (hQW : 3.5 * W ≤ Q)
    (hW : 50000 ≤ W) (hW'W : W / 2 ≤ W') (hWW : W' ≤ W) (A₀ A₁ : ℝ) :
    TernaryGoldbach.MinorArcs.oddSqSum α W' W A₀ A₁ ≤
      ⌈(A₁ - A₀) / (2 * q)⌉₊ * (q / Nat.totient q * (W / Real.log (W / (2 * q))) *
        TernaryGoldbach.MinorArcs.logSqSum W' W) := by sorry

end Helfgott
