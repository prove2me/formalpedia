-- Prove2me | Theorems.hex_61.hex_fb.Thm_ThreePrimes_ram_eq_sum_divisors
-- name    : ThreePrimes.ram_eq_sum_divisors
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:24.746907+00:00
-- url     : https://prove2.me/theorems/61fb8e33-e6e5-5a0a-b2df-18d7122552d4
-- title:
--   Ramanujan sums as divisor sums
-- statement:
--   For $q \ge 1$ and $n \in \mathbb Z$, the Ramanujan sum $c_q(n) = \sum_{(b, q) = 1} e(nb/q)$ satisfies
--   $$c_q(n) = \sum_{d \mid q,\ d \mid n} d\,\mu(q/d).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Ramanujan.lean#L42-L112

import Mathlib
import Definitions.hex_ae.hex_0b.Def_TP_ThreePrimes_Ramanujan

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.ram_eq_sum_divisors {q : ℕ} (hq : 0 < q) (n : ℤ) :
    ram q n = ∑ d ∈ q.divisors.filter (fun d : ℕ ↦ (d : ℤ) ∣ n), (d : ℂ) * ((μ (q / d) : ℤ) : ℂ) := by sorry
