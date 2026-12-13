-- Prove2me | Theorems.hex_b4.hex_34.Thm_Helfgott_mertensSqrt_book
-- name    : Helfgott.mertensSqrt_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T07:08:15.446229+00:00
-- url     : https://prove2.me/theorems/b434648e-3c96-5ae4-80ec-d25f495ce88f
-- title:
--   (M): Mertens square-root bound for 33 <= n <= 10^9
-- statement:
--   For every integer n with 33 <= n <= 10^9, 10^6 * (sum_{k<=n} mu(k))^2 <= 326041 * n, i.e. |M(n)| <= 0.571 * sqrt(n). This is hypothesis (M) of the note mobius003.tex.
-- source:
--   https://github.com/Garald1/RSBounds (MoebiusCert/Final.lean; note mobius003.tex)

import Mathlib

theorem Helfgott.mertensSqrt_book :
    ∀ n : ℕ, 33 ≤ n → n ≤ 10 ^ 9 →
      10 ^ 6 * (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k) ^ 2 ≤ 326041 * (n : ℤ) := by sorry
