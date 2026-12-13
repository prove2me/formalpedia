-- Prove2me | Theorems.hex_c0.hex_20.Thm_ThreePrimes_R_le_of_no_prime_triple
-- name    : ThreePrimes.R_le_of_no_prime_triple
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:36.526359+00:00
-- url     : https://prove2.me/theorems/c02001fc-4eb6-5d78-a113-87072672b132
-- title:
--   If N is not a sum of three primes, R(N) is small
-- statement:
--   With $R(N) = \sum_{a + b + c = N,\ a, b, c \ge 1} \Lambda(a)\Lambda(b)\Lambda(c)$, if $N$ is not a sum of three primes then
--   $$R(N) \le 3\lfloor\sqrt N\rfloor\lfloor\log_2 N\rfloor\, N(\log N)^3.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Reduction.lean#L94-L193

import Mathlib
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction Filter Asymptotics
open ThreePrimes

theorem ThreePrimes.R_le_of_no_prime_triple (N : ℕ)
    (h : ¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = N) :
    R N ≤ 3 * ((Nat.sqrt N * Nat.log 2 N : ℕ) * N) * Real.log N ^ 3 := by sorry
