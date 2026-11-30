-- Prove2me | Theorems.hex_68.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07934
-- name    : RamareSaouter2003.prime_interval_nat_ladder_c07934
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-13T10:19:57.445678+00:00
-- url     : https://prove2.me/theorems/6833625a-d105-4092-b8e1-4365fe5e351e
-- title:
--   Short prime intervals, ladder chunk 7934 of 8766
-- statement:
--   For every natural number $n$ with
--
--   $$
--   12423819217158574193 < n \le 12458994774103364083,
--   $$
--
--   there is a prime $p$ with
--
--   $$
--   n\left(1-\frac{1}{28{,}314{,}000}\right) < p < n.
--   $$
--
--   Role: chunk 7934 of 8766 (group 160 of 176) of the finite range 10726905041 < n <= 10^20 of the parent `RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`; consecutive chunks meet end to end.
--
--   **Formalization Note** The statement is the parent's natural-number form (`RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`) restricted to the given range; the endpoints are primes of the certificate ladder.
-- source:
--   Olivier Ramare and Yannick Saouter, Short effective intervals containing primes, Journal of Number Theory 98 (2003), pp. 10-33, Theorem 3 and Section 7 (computational range), https://ramare-olivier.github.io/Maths/gap.pdf (the source of the parent node). Finite verification of the range 10726905041 < n <= 10^20 by a ladder of primes certified with Pocklington's criterion (H. C. Pocklington, Proc. Cambridge Philos. Soc. 18 (1914), 29-30)

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic

namespace RamareSaouter2003

theorem prime_interval_nat_ladder_c07934 (n : Nat)
    (hn : 12423819217158574193 < n) (hupper : n <= 12458994774103364083) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by sorry

end RamareSaouter2003
