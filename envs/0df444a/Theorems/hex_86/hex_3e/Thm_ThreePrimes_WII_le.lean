-- Prove2me | Theorems.hex_86.hex_3e.Thm_ThreePrimes_WII_le
-- name    : ThreePrimes.WII_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:59.898409+00:00
-- url     : https://prove2.me/theorems/863ebd72-8658-5b9f-88d7-dd7d9b2a1156
-- title:
--   Simplifying the type II bound
-- statement:
--   Let $0 < p \le q$, $1 \le q \le N$ and $U, V \ge 1$. With $W_{II}(q, N, U, V) = 8N/q + 16N(1 + \log 2q)/U + 2N/V + 4q(1 + \log 2q)$ (`WII`),
--   $$W_{II}(q, N, U, V) \le (1 + \log 2N)\Big(\frac{8N}{p} + \frac{16N}{U} + \frac{2N}{V} + 4q\Big).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Conditional.lean#L73-L100

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.WII_le {q N U V : ℕ} {p : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : 1 ≤ q) (hqN : q ≤ N)
    (hU : 1 ≤ U) (hV : 1 ≤ V) :
    WII q N U V ≤ (1 + Real.log (2 * N)) * (8 * N / p + 16 * N / U + 2 * N / V + 4 * q) := by sorry
