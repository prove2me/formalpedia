-- Prove2me | Theorems.hex_bb.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08467
-- name    : RamareSaouter2003.prime_interval_nat_ladder_c08467
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-13T14:34:00.237615+00:00
-- url     : https://prove2.me/theorems/bbbf79e4-a281-4b79-b460-b5508a0b2430
-- title:
--   Short prime intervals, ladder chunk 8467 of 8766
-- statement:
--   For every natural number $n$ with
--
--   $$
--   48185106040783038209 < n \le 48302906583351579431,
--   $$
--
--   there is a prime $p$ with
--
--   $$
--   n\left(1-\frac{1}{28{,}314{,}000}\right) < p < n.
--   $$
--
--   Role: chunk 8467 of 8766 (group 170 of 176) of the finite range 10726905041 < n <= 10^20 of the parent `RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`; consecutive chunks meet end to end.
--
--   **Formalization Note** The statement is the parent's natural-number form (`RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`) restricted to the given range; the endpoints are primes of the certificate ladder.
-- source:
--   Olivier Ramare and Yannick Saouter, Short effective intervals containing primes, Journal of Number Theory 98 (2003), pp. 10-33, Theorem 3 and Section 7 (computational range), https://ramare-olivier.github.io/Maths/gap.pdf (the source of the parent node). Finite verification of the range 10726905041 < n <= 10^20 by a ladder of primes certified with Pocklington's criterion (H. C. Pocklington, Proc. Cambridge Philos. Soc. 18 (1914), 29-30)

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic

namespace RamareSaouter2003

theorem prime_interval_nat_ladder_c08467 (n : Nat)
    (hn : 48185106040783038209 < n) (hupper : n <= 48302906583351579431) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by sorry

end RamareSaouter2003
