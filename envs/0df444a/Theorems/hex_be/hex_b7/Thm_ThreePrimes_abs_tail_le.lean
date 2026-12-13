-- Prove2me | Theorems.hex_be.hex_b7.Thm_ThreePrimes_abs_tail_le
-- name    : ThreePrimes.abs_tail_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:15.002528+00:00
-- url     : https://prove2.me/theorems/beb77792-f020-52a3-8ce4-070a02d4d4b6
-- title:
--   The tail of the singular series
-- statement:
--   Let $\mathfrak s_N(q) = \mu(q)\,c_q(-N)/\varphi(q)^3$ (`sF`), where $c_q(n)$ is the Ramanujan sum, so that $\sum_q \mathfrak s_N(q)$ is the singular series of the ternary Goldbach problem. For $P \ge 1$,
--   $$\Big|\sum_{t \subseteq \{p \le P\},\ \prod_{p \in t} p > P} \mathfrak s_N\Big(\prod_{p \in t} p\Big)\Big| \le \frac{8}{\sqrt P}.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/SingularSeries.lean#L289-L340

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.abs_tail_le (N P : ℕ) (hP : 1 ≤ P) :
    |∑ t ∈ (primesLE P).powerset.filter (fun t ↦ ¬ ∏ p ∈ t, p ≤ P), sF N (∏ p ∈ t, p)| ≤
      8 / Real.sqrt P := by sorry
