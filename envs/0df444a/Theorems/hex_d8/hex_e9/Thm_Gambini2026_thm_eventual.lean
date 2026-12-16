-- Prove2me | Theorems.hex_d8.hex_e9.Thm_Gambini2026_thm_eventual
-- name    : Gambini2026.thm_eventual
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:24:18.103211+00:00
-- url     : https://prove2.me/theorems/d8e9c053-cdf1-5baa-a81e-c4e74dc5940a
-- title:
--   Theorem 3.2: the eventual valuation of s(a p^n, a p^n - k)
-- statement:
--   For a prime p, k >= 2, a >= 1 not divisible by p, n >= 1 with p^n > k and n > D_p(k) + v_p(c_k), v_p(s(a p^n, a p^n - k)) = r_k n + v_p(c_k).
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Theorem 3.2

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem thm_eventual (p : ℕ) [Fact p.Prime] (k a n : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a) (hn : 1 ≤ n)
    (hpa : ¬ p ∣ a) (h1 : k < p ^ n) (h2 : Dp p k + padicValRat p (ck k) < n) :
    (padicValNat p (Nat.stirlingFirst (a * p ^ n) (a * p ^ n - k)) : ℤ) =
      rk k * n + padicValRat p (ck k) := by
  sorry

end Gambini2026
