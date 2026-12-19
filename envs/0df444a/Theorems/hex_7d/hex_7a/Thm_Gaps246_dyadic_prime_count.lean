-- Prove2me | Theorems.hex_7d.hex_7a.Thm_Gaps246_dyadic_prime_count
-- name    : Gaps246.dyadic_prime_count
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:07:17.355723+00:00
-- url     : https://prove2.me/theorems/7d7abded-03d5-5c40-a4a0-22afdd94cfc6
-- title:
--   Dyadic prime count for the enlarged prime moment
-- statement:
--   For sufficiently large integers $N$, the prime count in $(N,2N]$ differs from $N/\log N$ by at most $CN/(\log N)^2$.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), NumberTheory/PNT and NumberTheory/DyadicPNT. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Mathlib

theorem Gaps246.dyadic_prime_count : ∃ (C : ℝ) (N₀ : ℕ), ∀ N ≥ N₀,
    |((Nat.primeCounting (2*N):ℝ) - Nat.primeCounting N) - N / Real.log N| ≤
      C * N / Real.log N ^ 2 := by sorry
