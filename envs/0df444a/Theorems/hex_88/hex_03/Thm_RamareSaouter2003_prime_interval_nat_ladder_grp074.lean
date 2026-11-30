-- Prove2me | Theorems.hex_88.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp074
-- name    : RamareSaouter2003.prime_interval_nat_ladder_grp074
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-12T05:45:35.231012+00:00
-- url     : https://prove2.me/theorems/880351fd-15c4-4175-afac-62d793f3b16a
-- title:
--   Short prime intervals, ladder group 74 of 176
-- statement:
--   For every natural number $n$ with
--
--   $$
--   75655853035559 < n \le 85608001936621,
--   $$
--
--   there is a prime $p$ with
--
--   $$
--   n\left(1-\frac{1}{28{,}314{,}000}\right) < p < n.
--   $$
--
--   Role: group 74 of 176 of the finite range 10726905041 < n <= 10^20 of the parent `RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`; the groups meet end to end and each is proved from its 50 consecutive ladder chunks (chunks 3651 to 3700 of 8766).
--
--   **Formalization Note** The statement is the parent's natural-number form (`RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`) restricted to the given range; the endpoints are primes of the certificate ladder.
-- source:
--   Olivier Ramare and Yannick Saouter, Short effective intervals containing primes, Journal of Number Theory 98 (2003), pp. 10-33, Theorem 3 and Section 7 (computational range), https://ramare-olivier.github.io/Maths/gap.pdf (the source of the parent node). Finite verification of the range 10726905041 < n <= 10^20 by a ladder of primes certified with Pocklington's criterion (H. C. Pocklington, Proc. Cambridge Philos. Soc. 18 (1914), 29-30)

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic

namespace RamareSaouter2003

theorem prime_interval_nat_ladder_grp074 (n : Nat)
    (hn : 75655853035559 < n) (hupper : n <= 85608001936621) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by sorry

end RamareSaouter2003
