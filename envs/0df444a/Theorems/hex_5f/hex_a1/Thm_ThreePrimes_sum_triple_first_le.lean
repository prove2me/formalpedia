-- Prove2me | Theorems.hex_5f.hex_a1.Thm_ThreePrimes_sum_triple_first_le
-- name    : ThreePrimes.sum_triple_first_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:36.435269+00:00
-- url     : https://prove2.me/theorems/5fa1baaa-8a49-5477-85bf-8e1ed88f161c
-- title:
--   Triples whose first entry lies in a set
-- statement:
--   For $N \in \mathbb N$ and a predicate $P$, the number of $(a, b, c) \in [1, N]^3$ with $a + b + c = N$ and $P(a)$ is at most $N \cdot \#\{n \le N : P(n)\}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Reduction.lean#L63-L85

import Mathlib
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction Filter Asymptotics
open ThreePrimes

theorem ThreePrimes.sum_triple_first_le (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
      (if a + b + c = N ∧ P a then (1 : ℝ) else 0) ≤ ((Icc 1 N).filter P).card * N := by sorry
