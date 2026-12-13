-- Prove2me | Theorems.hex_4d.hex_74.Thm_ThreePrimes_parseval
-- name    : ThreePrimes.parseval
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:24.750222+00:00
-- url     : https://prove2.me/theorems/4d7421ff-c527-5958-bc71-bb0a1df760ac
-- title:
--   Parseval for S(N, α) on M points
-- statement:
--   With $S(N, \alpha) = \sum_{1 \le n \le N} \Lambda(n) e(n\alpha)$, if $M > N$ then
--   $$\sum_{0 \le j < M} |S(N, j/M)|^2 = M \sum_{1 \le n \le N} \Lambda(n)^2.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/CircleMethod.lean#L144-L190

import Mathlib
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction
open ThreePrimes

theorem ThreePrimes.parseval {N M : ℕ} (hM : N < M) :
    ∑ j ∈ range M, ‖S N (j / M)‖ ^ 2 = M * ∑ n ∈ Icc 1 N, Λ n ^ 2 := by sorry
