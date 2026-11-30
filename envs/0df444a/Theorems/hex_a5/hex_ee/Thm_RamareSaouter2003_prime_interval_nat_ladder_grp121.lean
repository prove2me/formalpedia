-- Prove2me | Theorems.hex_a5.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp121
-- name    : RamareSaouter2003.prime_interval_nat_ladder_grp121
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-12T19:29:40.304205+00:00
-- url     : https://prove2.me/theorems/a5ee7fe5-5fe3-4ddd-8277-5209cb53ea11
-- title:
--   Short prime intervals, ladder group 121 of 176
-- statement:
--   For every natural number $n$ with
--
--   $$
--   52577951070072157 < n \le 60561120261956563,
--   $$
--
--   there is a prime $p$ with
--
--   $$
--   n\left(1-\frac{1}{28{,}314{,}000}\right) < p < n.
--   $$
--
--   Role: group 121 of 176 of the finite range 10726905041 < n <= 10^20 of the parent `RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`; the groups meet end to end and each is proved from its 50 consecutive ladder chunks (chunks 6001 to 6050 of 8766).
--
--   **Formalization Note** The statement is the parent's natural-number form (`RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`) restricted to the given range; the endpoints are primes of the certificate ladder.
-- source:
--   Olivier Ramare and Yannick Saouter, Short effective intervals containing primes, Journal of Number Theory 98 (2003), pp. 10-33, Theorem 3 and Section 7 (computational range), https://ramare-olivier.github.io/Maths/gap.pdf (the source of the parent node). Finite verification of the range 10726905041 < n <= 10^20 by a ladder of primes certified with Pocklington's criterion (H. C. Pocklington, Proc. Cambridge Philos. Soc. 18 (1914), 29-30)

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic

namespace RamareSaouter2003

theorem prime_interval_nat_ladder_grp121 (n : Nat)
    (hn : 52577951070072157 < n) (hupper : n <= 60561120261956563) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by sorry

end RamareSaouter2003
