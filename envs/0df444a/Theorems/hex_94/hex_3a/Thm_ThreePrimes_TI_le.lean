-- Prove2me | Theorems.hex_94.hex_3a.Thm_ThreePrimes_TI_le
-- name    : ThreePrimes.TI_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:50.435947+00:00
-- url     : https://prove2.me/theorems/943a352d-5f84-5ffd-96b0-2966aab7973c
-- title:
--   Simplifying the type I bound
-- statement:
--   Let $0 < p \le q$, $1 \le q \le N$ and $1 \le U \le N$. With $T_I(q, N, U) = (4U/q + 1)\cdot 4q(1 + \log 2q) + 4q + (8N/q)(1 + \log U)$ (`TI`),
--   $$T_I(q, N, U) \le (1 + \log 2N)\Big(16U + 8q + \frac{8N}{p}\Big).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Conditional.lean#L29-L58

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.TI_le {q N U : ℕ} {p : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : 1 ≤ q) (hqN : q ≤ N)
    (hU : 1 ≤ U) (hUN : U ≤ N) :
    TI q N U ≤ (1 + Real.log (2 * N)) * (16 * U + 8 * q + 8 * N / p) := by sorry
