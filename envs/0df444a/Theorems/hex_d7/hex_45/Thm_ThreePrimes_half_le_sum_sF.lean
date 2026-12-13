-- Prove2me | Theorems.hex_d7.hex_45.Thm_ThreePrimes_half_le_sum_sF
-- name    : ThreePrimes.half_le_sum_sF
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:04.179602+00:00
-- url     : https://prove2.me/theorems/d74589dd-5701-50fb-a55d-bbe879c6853f
-- title:
--   The singular series is at least 1/2 for odd N
-- statement:
--   Let $\mathfrak s_N(q) = \mu(q)\,c_q(-N)/\varphi(q)^3$ (`sF`), where $c_q(n)$ is the Ramanujan sum, so that $\sum_q \mathfrak s_N(q)$ is the singular series of the ternary Goldbach problem. If $N$ is odd and $P \ge 256$, then $\sum_{1 \le q \le P} \mathfrak s_N(q) \ge 1/2$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/SingularSeries.lean#L408-L422

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.half_le_sum_sF {N : ℕ} (hN : Odd N) {P : ℕ} (hP : 256 ≤ P) :
    1 / 2 ≤ ∑ q ∈ Icc 1 P, sF N q := by sorry
