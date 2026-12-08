-- Prove2me | Theorems.hex_7f.hex_f3.Thm_OptDQI_eq_A11
-- name    : OptDQI.eq_A11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:04.46608+00:00
-- url     : https://prove2.me/theorems/7ff3d7f7-d056-57f0-9bb6-3fdb537eb64a
-- title:
--   Appendix A 1, (A11) — expected XP successes below $(\tfrac12+R)m$
-- statement:
--   Let $k\ge1$ and $m\ge1$ be integers, $b=2k$, $0<R<1$ and $B=bRm$. For every allocation $s_1,\dots,s_m\in\{0,\dots,b\}$ with $\sum_is_i\le B$, if $X_i\sim\mathrm{Ber}(P[s_i])$ with $P$ the table (A9), then
--
--   $$
--   \mathbb E\Big[\sum_{i=1}^mX_i\Big]=\sum_{i=1}^mP[s_i]<\Big(\tfrac12+R\Big)m.
--   $$
--
--   Together with Hoeffding's inequality this bounds the success probability of one trial of Extended Prange's algorithm in Theorem IV.7.
--
--   Differences from the source:
--   - generalization: $m=2^{2k}-1$ constraints (TBT-OPI) → every $m\ge1$; reason: the derivation (A10)-(A11) never uses the form of $m$; $m=2^{2k}-1$ is a special case
--   - encoding: $\mathbb E[\sum_iX_i]$ for $X_i\sim\mathrm{Ber}(P[s_i])$ → $\sum_i P_{A9}[s_i]$; reason: linearity of expectation, as on p. 43; same quantity
--   - reading: the chain of (in)equalities (A11) → its end-to-end conclusion $\mathbb E<(\tfrac12+R)m$; reason: the intermediate expressions are steps of the derivation; the conclusion is the claim used in Theorem IV.7
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, pp. 43-44, Appendix A 1, eqs. (A10)-(A11)

import Mathlib
import Definitions.hex_c7.hex_f4.Def_OptDQI_XP

namespace OptDQI

/-- Appendix A 1, eq. (A11) (arXiv:2510.10967v2, p. 44). Let $k \ge 1$, $m \ge 1$, $b = 2k$, $0 < R < 1$
and $B = bRm$. For every allocation $s_1, \dots, s_m \in \{0, \dots, b\}$ with $\sum_i s_i \le B$, the expected
number of satisfied constraints under the (A9) overlaps is less than $(\tfrac12 + R)m$:
$\sum_{i=1}^m P[s_i] < (\tfrac12 + R) m$. -/
theorem eq_A11 (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (R : ℝ) (hR0 : 0 < R) (hR1 : R < 1)
    (s : Fin m → ℕ) (hs : ∀ i, s i ≤ 2 * k)
    (hB : (((∑ i, s i : ℕ)) : ℝ) ≤ (2 * k : ℝ) * R * m) :
    ∑ i, overlapTableA9 k (s i) < (1 / 2 + R) * m := by sorry

end OptDQI
