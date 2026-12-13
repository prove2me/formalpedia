-- Prove2me | Theorems.hex_ca.hex_af.Thm_ThreePrimes_norm_logPrim_succ_sub_le
-- name    : ThreePrimes.norm_logPrim_succ_sub_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:20.176473+00:00
-- url     : https://prove2.me/theorems/caaf430b-34b4-5b66-9280-1f082f95c5d5
-- title:
--   Comparing the sum and the integral of (log u)^j u^(−s)
-- statement:
--   Let $F_j$ be the antiderivative of $(\log u)^j u^{-s}$ (`logPrim`). If $\operatorname{Re} s \ge 1$, $s \ne 1$ and $n \ge 1$, then
--   $$\big|F_j(n + 1) - F_j(n) - (\log n)^j n^{-s}\big| \le \frac{(j + |s|)(2 + \log n)^j}{n^2}.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/ZetaLogSeries.lean#L128-L155

import Mathlib
import Definitions.hex_fc.hex_25.Def_TP_ThreePrimes_ZetaLogSeries

open Finset Filter Topology
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.norm_logPrim_succ_sub_le {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) (j : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖logPrim s j ((n : ℝ) + 1) - logPrim s j n - logPowCpow j s n‖ ≤
      (j + ‖s‖) * (2 + Real.log n) ^ j / (n : ℝ) ^ 2 := by sorry
