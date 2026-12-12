-- Prove2me | Theorems.hex_86.hex_f1.Thm_Helfgott_mertens_small_cert_gap
-- name    : Helfgott.mertens_small_cert_gap
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T06:01:18.357355+00:00
-- url     : https://prove2.me/theorems/86f1114a-d2f6-5308-8d14-1ef166a76acf
-- title:
--   Mertens lower, small range 3<=N<=10^4: log(N+1)-log(3/sqrt2) <= sum Lambda(n)/n (kernel certificate)
-- statement:
--   The small-range Mertens lower bound **[H, (2.13)]**: for `3 ≤ N ≤ 10^4`, $\log(N+1)-\log(3/\sqrt2)\le\sum_{n\le N}\Lambda(n)/n$. This is verified by a kernel-checked interval walk (a certified floating-point/integer invariant over `N=3..10000`), cf. Helfgott\'s `SmallMertensLower.lean` / `MertWalk.mertens_lower_le`.

import Mathlib
open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem mertens_small_cert_gap {N : ℕ} (h1 : 3 ≤ N) (h2 : N ≤ 10 ^ 4) :
    Real.log (N + 1) - Real.log (3 / √(2 : ℝ)) ≤
      ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℝ) / n := by sorry

end Helfgott
