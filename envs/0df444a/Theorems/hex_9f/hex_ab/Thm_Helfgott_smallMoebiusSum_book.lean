-- Prove2me | Theorems.hex_9f.hex_ab.Thm_Helfgott_smallMoebiusSum_book
-- name    : Helfgott.smallMoebiusSum_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T07:08:15.432752+00:00
-- url     : https://prove2.me/theorems/9fabefb4-0583-56f7-9ab2-e00aafc83c92
-- title:
--   (m): the Moebius quotient sum is small on 11815 <= n <= 6*10^5
-- statement:
--   For every integer n with 11815 <= n <= 600000, |sum_{k<=n} mu(k)/k| * log(n+1) <= 0.03. This is hypothesis (m) of the note mobius003.tex, a finite check over Möbius values.
-- source:
--   https://github.com/Garald1/RSBounds (MoebiusCert/MsSeg.lean, MoebiusCert/Agg/Ms.lean; note mobius003.tex)

import Mathlib

theorem Helfgott.smallMoebiusSum_book :
    ∀ n : ℕ, 11815 ≤ n → n ≤ 6 * 10 ^ 5 →
      |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log ((n : ℝ) + 1) ≤ 0.03 := by sorry
