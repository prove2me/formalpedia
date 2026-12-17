-- Prove2me | Theorems.hex_cd.hex_8d.Thm_Sublemma_OEIS_oeis_a213892
-- name    : Sublemma.OEIS.oeis_a213892
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:24.131017+00:00
-- url     : https://prove2.me/theorems/cd8dbf57-124d-5c0d-af70-a63a2460ee2e
-- title:
--   OEIS A213892: fixed points of the minimal number of 3's in n*[n,3,...,3,n] = [x,...,x]
-- statement:
--   # OEIS A213892: fixed points of the minimal number of 3's in n*[n,3,...,3,n] = [x,...,x]
--
--   Source: https://oeis.org/A213892
--
--   For `n ≥ 2`, let `h(n)` be the least number `m ≥ 1` of 3's such that the simple continued
--   fraction of `n * [n, 3, ..., 3, n]` (with `m` copies of 3) has equal first and last entries.
--   A213892 lists the fixed points of `h`, i.e. the `n ≥ 2` with `h(n) = n`.
--
--   The entry conjectures that these are prime numbers analogous to
--   A000057, with the Fibonacci recurrence replaced by `f(n) = 3 f(n-1) + f(n-2)` (A006190, A003688, A052924): a prime is
--   in the sequence if and only if it divides some term of every sequence satisfying
--   `f(n) = 3 f(n-1) + f(n-2)` with arbitrary positive integer initial values `f(1)`, `f(2)`.
--
--   Conventions: `cfVal` evaluates a finite simple continued fraction; `cfList` computes the
--   canonical expansion of a rational by the floor algorithm (last entry `> 1` unless there is a single
--   entry), with fuel `q.den + 1`, which exceeds the number of steps of the Euclidean algorithm.
--   `h` is an `sInf` (0 if no `m` works). The recurrence sequences are indexed from 0 here:
--   `F f1 f2 0 = f1`, `F f1 f2 1 = f2`. The conjecture is stated for primes `p` as
--   `IsTerm p ↔ ∀ f1 f2 ≥ 1, ∃ n, p ∣ F f1 f2 n` (for `p ≥ 2`, `h p = p` is membership).
-- source:
--   https://oeis.org/A213892

import Mathlib
import Definitions.hex_cd.hex_d4.Def_Sublemma_Rem_oeis_A213892

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a213892 :
    ∀ p : ℕ, p.Prime →
      (IsTerm p ↔ ∀ f1 f2 : ℕ, 1 ≤ f1 → 1 ≤ f2 → ∃ n : ℕ, p ∣ F f1 f2 n) := by sorry
end Sublemma.OEIS
