-- Prove2me | Theorems.hex_99.hex_cf.Thm_ElliottHalberstam_sum_primSq_le
-- name    : ElliottHalberstam.sum_primSq_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:53:29.824419+00:00
-- url     : https://prove2.me/theorems/99cf124c-62c8-5fbf-81d4-3ca31eda5abc
-- title:
--   The large sieve for primitive characters
-- statement:
--   For $x \in \mathbb R$ and $r \in \mathbb N$, with $N = \lfloor x \rfloor$,
--   $$\sum_{1 \le d \le r} \frac{d}{\varphi(d)} \sum_{\chi \bmod d \text{ primitive}} |\psi(x, \chi)|^2 \le (4N + 5r^2 + 4) \sum_{0 < n \le N} \Lambda(n)^2.$$
--
--   _Role:_ the multiplicative large sieve inequality with explicit constants, applied to $\Lambda$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean#L305-L327

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_primSq_le (x : ℝ) (r : ℕ) :
    ∑ d ∈ Icc 1 r, (d : ℝ) / d.totient * primSq x d ≤
      (4 * ⌊x⌋₊ + 5 * (r : ℝ) ^ 2 + 4) * ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 := by sorry
