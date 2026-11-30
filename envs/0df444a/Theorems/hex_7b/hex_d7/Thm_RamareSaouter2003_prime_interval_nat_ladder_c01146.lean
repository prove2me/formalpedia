-- Prove2me | Theorems.hex_7b.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01146
-- name    : RamareSaouter2003.prime_interval_nat_ladder_c01146
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-11T02:49:05.105517+00:00
-- url     : https://prove2.me/theorems/7bd7f879-b8ee-4653-a96d-7b76368ce131
-- title:
--   Short prime intervals, ladder chunk 1146 of 8766
-- statement:
--   For every natural number $n$ with
--
--   $$
--   145426325669 < n \le 145789718779,
--   $$
--
--   there is a prime $p$ with
--
--   $$
--   n\left(1-\frac{1}{28{,}314{,}000}\right) < p < n.
--   $$
--
--   Role: chunk 1146 of 8766 (group 23 of 176) of the finite range 10726905041 < n <= 10^20 of the parent `RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`; consecutive chunks meet end to end.
--
--   **Formalization Note** The statement is the parent's natural-number form (`RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`) restricted to the given range; the endpoints are primes of the certificate ladder.
-- source:
--   Olivier Ramare and Yannick Saouter, Short effective intervals containing primes, Journal of Number Theory 98 (2003), pp. 10-33, Theorem 3 and Section 7 (computational range), https://ramare-olivier.github.io/Maths/gap.pdf (the source of the parent node). Finite verification of the range 10726905041 < n <= 10^20 by a ladder of primes certified with Pocklington's criterion (H. C. Pocklington, Proc. Cambridge Philos. Soc. 18 (1914), 29-30)

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic

namespace RamareSaouter2003

theorem prime_interval_nat_ladder_c01146 (n : Nat)
    (hn : 145426325669 < n) (hupper : n <= 145789718779) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by sorry

end RamareSaouter2003
