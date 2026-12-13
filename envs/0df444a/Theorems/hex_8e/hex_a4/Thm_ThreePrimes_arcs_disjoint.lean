-- Prove2me | Theorems.hex_8e.hex_a4.Thm_ThreePrimes_arcs_disjoint
-- name    : ThreePrimes.arcs_disjoint
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:49.919434+00:00
-- url     : https://prove2.me/theorems/8ea44acd-4f73-5af5-aa28-a23e611cc9b1
-- title:
--   The major arcs are disjoint
-- statement:
--   Let $\mathcal I_P = \{(q, a) : 1 \le q \le P,\ 0 \le a < q,\ (a, q) = 1\}$ (`arcIdx`). For $M, N, L$, the major arc around $a/q$ is $\mathfrak M(q, a) = \{0 \le j < M : \|j/M - a/q\| \le L/N\}$ (`arc`), and the minor arcs $\mathfrak m$ are the $j < M$ in no major arc (`minor`). If $P \ge 1$ and $2LP^2 < N$, the major arcs $\mathfrak M(q, a)$, $(q, a) \in \mathcal I_P$, are pairwise disjoint.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Arcs.lean#L134-L155

import Mathlib
import Definitions.hex_b5.hex_f0.Def_TP_ThreePrimes_Arcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical
open ThreePrimes

theorem ThreePrimes.arcs_disjoint {M N L P : ℕ} (hP : 1 ≤ P) (hLP : 2 * L * P ^ 2 < N) :
    (arcIdx P : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint (arc M N L) := by sorry
