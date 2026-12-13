-- Prove2me | Theorems.hex_84.hex_ea.Thm_ThreePrimes_typeII_block_real
-- name    : ThreePrimes.typeII_block_real
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:33.963577+00:00
-- url     : https://prove2.me/theorems/84ea30b5-b640-59a5-a774-bb75bc5d96dc
-- title:
--   The type II bound on one dyadic block
-- statement:
--   Let $q \ge 2$, $U, V \ge 1$, and reals $M > 0$, $k \ge 0$ with $Mk \le N$, $U \le M$ and $MV \le N$. With $W_{II}(q, N, U, V) = 8N/q + 16N(1 + \log 2q)/U + 2N/V + 4q(1 + \log 2q)$ (`WII`),
--   $$Mk\Big(\frac{4k}{q} + 1\Big)\big(2M + 4q(1 + \log 2q)\big) \le N\,W_{II}(q, N, U, V).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Vinogradov.lean#L265-L308

import Mathlib
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.typeII_block_real {N U V q : ℕ} (hq : 2 ≤ q) (hU : 1 ≤ U) (hV : 1 ≤ V) {M k : ℝ}
    (hM0 : 0 < M) (hk0 : 0 ≤ k) (hMk : M * k ≤ N) (hMU : (U : ℝ) ≤ M) (hMV : M * V ≤ N) :
    M * k * ((4 * k / q + 1) * (2 * M + 4 * q * (1 + Real.log (2 * q)))) ≤ N * WII q N U V := by sorry
