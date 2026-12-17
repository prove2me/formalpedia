-- Prove2me | Theorems.hex_ad.hex_61.Thm_Sublemma_OEIS_oeis_a355374
-- name    : Sublemma.OEIS.oeis_a355374
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:32.544485+00:00
-- url     : https://prove2.me/theorems/ad619699-2432-50f5-8106-d58af802286b
-- title:
--   OEIS A355374: number of proper divisors equals the binary weight of the previous term
-- statement:
--   # OEIS A355374: number of proper divisors equals the binary weight of the previous term
--
--   Source: https://oeis.org/A355374
--   Credit: Sudharsan Rajendiran
--
--   A355374: `a(1) = 1`; for `n > 1`, `a(n)` is the smallest positive number that has not yet appeared
--   such that the number of proper divisors of `a(n)` equals the number of 1-bits in the binary
--   expansion of `a(n-1)`. The sequence is conjectured to be a permutation of the positive integers
--   (Scott R. Shannon, Jun 2022); this is what we state. (The list of fixed points among the first 700
--   terms is an observation, not part of the statement.)
--
--   Conventions: the proper divisors of `m` are the divisors less than `m` (`Nat.properDivisors`, so
--   `1` has none); the number of 1-bits of `x` is the sum of its binary digits `(Nat.digits 2 x).sum`.
--   `terms k = [a(k+1), ..., a(1)]` (newest first) and `next l` is the least positive `m` not in `l`
--   with the required property relative to the head of `l` (as an `sInf`; such `m` exists, e.g. a
--   large power of a prime). The permutation claim is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`
--   (offset 1; `a 0` is a junk value).
-- source:
--   https://oeis.org/A355374

import Mathlib
import Definitions.hex_7b.hex_74.Def_Sublemma_Rem_oeis_A355374

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a355374 : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by sorry
end Sublemma.OEIS
