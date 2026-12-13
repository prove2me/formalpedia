-- Prove2me | Theorems.hex_8d.hex_38.Thm_ThreePrimes_S_cube_mul_e
-- name    : ThreePrimes.S_cube_mul_e
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:24.837887+00:00
-- url     : https://prove2.me/theorems/8d38be68-51ee-5065-a4be-0bd4183775a1
-- title:
--   Expanding S(N, α)³
-- statement:
--   With $S(N, \alpha) = \sum_{1 \le n \le N} \Lambda(n) e(n\alpha)$, for all $N, M, j$,
--   $$S(N, j/M)^3\, e(-Nj/M) = \sum_{a, b, c = 1}^{N} \Lambda(a)\Lambda(b)\Lambda(c)\, e\big((a + b + c - N)j/M\big).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/CircleMethod.lean#L94-L106

import Mathlib
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction
open ThreePrimes

theorem ThreePrimes.S_cube_mul_e (N M j : ℕ) :
    S N (j / M) ^ 3 * e (-(N * j / M)) =
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
        ((Λ a * Λ b * Λ c : ℝ) : ℂ) * e (((a : ℝ) + b + c - N) * j / M) := by sorry
