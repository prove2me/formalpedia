-- Prove2me | Theorems.hex_c1.hex_94.Thm_ThreePrimes_minor_approx
-- name    : ThreePrimes.minor_approx
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:52.65286+00:00
-- url     : https://prove2.me/theorems/c1944aee-051c-53ec-a7ca-b83f3179ee4d
-- title:
--   Points on the minor arcs have a large Dirichlet denominator
-- statement:
--   Let $\mathcal I_P = \{(q, a) : 1 \le q \le P,\ 0 \le a < q,\ (a, q) = 1\}$ (`arcIdx`). For $M, N, L$, the major arc around $a/q$ is $\mathfrak M(q, a) = \{0 \le j < M : \|j/M - a/q\| \le L/N\}$ (`arc`), and the minor arcs $\mathfrak m$ are the $j < M$ in no major arc (`minor`). If $j \in \mathfrak m$ and $1 \le L \le N$, there are $a \in \mathbb Z$ and $q$ with $P < q$, $qL \le N$, $(a, q) = 1$ and $|j/M - a/q| \le 1/q^2$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Arcs.lean#L174-L239

import Mathlib
import Definitions.hex_b5.hex_f0.Def_TP_ThreePrimes_Arcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical
open ThreePrimes

theorem ThreePrimes.minor_approx {M N L P j : ℕ} (hj : j ∈ minor M N L P) (hL : 1 ≤ L) (hLN : L ≤ N) :
    ∃ a : ℤ, ∃ q : ℕ, P < q ∧ q * L ≤ N ∧ IsCoprime a q ∧
      |(j : ℝ) / M - a / q| ≤ 1 / (q : ℝ) ^ 2 := by sorry
