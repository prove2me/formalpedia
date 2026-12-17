-- Prove2me | Theorems.hex_aa.hex_4a.Thm_OptDQI_eq_A9
-- name    : OptDQI.eq_A9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:10.709528+00:00
-- url     : https://prove2.me/theorems/aa4abc6b-b878-5687-a034-d8a8265578c3
-- title:
--   Appendix A 1, (A9) — Extended Prange's overlap table for $S_k$
-- statement:
--   Let $k$ be a positive integer. For $0\le s\le 2k$ let $P[s]$ be the largest fraction $|C\cap S_k|/|C|$ over nonempty affine subspaces $C\subseteq\mathbb F_2^{2k}$ of codimension $s$. Then
--
--   $$
--   P[s]=\begin{cases}\tfrac12-\tfrac1{2^{k+1}}&s=0\\ \tfrac12&s=1\\ \tfrac12+\tfrac1{2^{k-s+2}}&1<s\le k\\ 1&s>k.\end{cases}
--   $$
--
--   These are the per-coordinate success probabilities that the expectation bound (A11) and the goal, Theorem IV.7, use.
--
--   Differences from the source:
--   - encoding: $\max$ over affine $A\subseteq\mathbb F_{2^b}$ of codimension $s$ (Definition II.5) → `xpOverlap k (Sset k) s`, a real `sSup` over nonempty affine subspaces with `finrank + s = 2k`, for $s\le 2k$; reason: the set of values is finite and nonempty for $s\le 2k$, so the `sSup` is the maximum
--   - encoding: $\mathbb F_2^{2k}$ with coordinates $x_1,\dots,x_{2k}$ and $S_k$ via $\sum_i x_ix_{i+k}$ → pairs $(x,y)\in\mathbb F_2^k\times\mathbb F_2^k$ with $y_i=x_{i+k}$, $R_k,S_k$ as in (10)-(11); reason: the paper's own equivalent form (10)-(11) of the same sets; same instances
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 43, Appendix A 1, eq. (A9)

import Mathlib
import Definitions.hex_c7.hex_f4.Def_OptDQI_XP

namespace OptDQI

/-- Appendix A 1, eq. (A9) (arXiv:2510.10967v2, p. 43), as derived from (97): for every positive integer
$k$ and every codimension $0 \le s \le 2k$, Extended Prange's best overlap with the Maiorana–McFarland set,
$P[s] = \max_{C} |C \cap S_k| / |C|$ over nonempty affine $C \subseteq \mathbb F_2^{2k}$ of codimension $s$,
equals the (A9) value: $\tfrac12 - 2^{-(k+1)}$ ($s = 0$), $\tfrac12$ ($s = 1$),
$\tfrac12 + 2^{-(k-s+2)}$ ($1 < s \le k$), $1$ ($s > k$). -/
theorem eq_A9 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ 2 * k) :
    xpOverlap k (Sset k) s = overlapTableA9 k s := by sorry

end OptDQI
