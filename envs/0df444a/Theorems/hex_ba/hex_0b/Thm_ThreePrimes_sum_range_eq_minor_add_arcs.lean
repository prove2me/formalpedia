-- Prove2me | Theorems.hex_ba.hex_0b.Thm_ThreePrimes_sum_range_eq_minor_add_arcs
-- name    : ThreePrimes.sum_range_eq_minor_add_arcs
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:47.787333+00:00
-- url     : https://prove2.me/theorems/ba0bb944-2095-5d78-ab08-19100acbf743
-- title:
--   Splitting the circle into major and minor arcs
-- statement:
--   Let $\mathcal I_P = \{(q, a) : 1 \le q \le P,\ 0 \le a < q,\ (a, q) = 1\}$ (`arcIdx`). For $M, N, L$, the major arc around $a/q$ is $\mathfrak M(q, a) = \{0 \le j < M : \|j/M - a/q\| \le L/N\}$ (`arc`), and the minor arcs $\mathfrak m$ are the $j < M$ in no major arc (`minor`). If $P \ge 1$ and $2LP^2 < N$, then for every $g : \mathbb N \to \mathbb C$
--   $$\sum_{0 \le j < M} g(j) = \sum_{j \in \mathfrak m} g(j) + \sum_{(q, a) \in \mathcal I_P} \sum_{j \in \mathfrak M(q, a)} g(j).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Arcs.lean#L157-L172

import Mathlib
import Definitions.hex_b5.hex_f0.Def_TP_ThreePrimes_Arcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical
open ThreePrimes

theorem ThreePrimes.sum_range_eq_minor_add_arcs {M N L P : ℕ} (hP : 1 ≤ P) (hLP : 2 * L * P ^ 2 < N)
    (g : ℕ → ℂ) :
    ∑ j ∈ range M, g j = ∑ j ∈ minor M N L P, g j + ∑ x ∈ arcIdx P, ∑ j ∈ arc M N L x, g j := by sorry
