-- Prove2me | Theorems.hex_71.hex_89.Thm_ChoresWMMS_inequality_3
-- name    : ChoresWMMS.inequality_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:20:19.568957+00:00
-- url     : https://prove2.me/theorems/718908d4-1430-5295-b86a-95aab8dad549
-- title:
--   Inequality (3): $m_1+\cdots+m_{i-1}\le \frac19 m_i$ in the Theorem 4 instance
-- statement:
--   This is Inequality (3) in the construction of the hard instance of Theorem 4 (Section 5.1).
--
--   Let $0<\epsilon<1$, let $k>4/\epsilon^2$ be an integer, and set $\Delta=2^k$. Group $G_i$ has $n_i=\Delta^{i-1}$ agents. Block $M_i$ has $m_1=1$ item and $m_i=\tfrac32\,n_i=\tfrac32\,\Delta^{i-1}$ items for $i\ge2$. Then, for every $2\le i\le k-1$,
--
--   $$
--   m_1+\cdots+m_{i-1}\;\le\;\frac32\cdot\frac{\Delta^{i-1}}{\Delta-1}\;<\;2\cdot\Delta^{i-2}\;\le\;\frac16\cdot\Delta^{i-1}\;=\;\frac19\, m_i .
--   $$
--
--   In particular $9\,(m_1+\cdots+m_{i-1})\le m_i$. Since $|M_i^1|=\tfrac13 m_i$, the set $T_i\subseteq M^1_i$ of size $\tfrac13 m_i-(m_1+\cdots+m_{i-1})$ is therefore well defined. So are $T'_i=M^1_i\setminus T_i$ and $B_i=M_1\cup\dots\cup M_{i-1}\cup T_i$. Moreover, $|B_i|=\tfrac13 m_i$ is much larger than $|M_1\cup\dots\cup M_{i-1}|$.
--
--   **Formalization Note.** $m_j$ is `T4.blockSize k j`, a natural number. The chain is stated over $\mathbb R$, and the consequence $9\sum_{j<i}m_j\le m_i$ is also stated over $\mathbb N$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 5.1, p. 16, Inequality (3)

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem inequality_3 (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k)
    (i : ℕ) (hi2 : 2 ≤ i) (hik : i ≤ k - 1) :
    (∑ j ∈ Finset.Ico 1 i, (T4.blockSize k j : ℝ)) ≤
        3 / 2 * ((2 : ℝ) ^ k) ^ (i - 1) / ((2 : ℝ) ^ k - 1) ∧
      3 / 2 * ((2 : ℝ) ^ k) ^ (i - 1) / ((2 : ℝ) ^ k - 1) < 2 * ((2 : ℝ) ^ k) ^ (i - 2) ∧
      2 * ((2 : ℝ) ^ k) ^ (i - 2) ≤ ((2 : ℝ) ^ k) ^ (i - 1) / 6 ∧
      ((2 : ℝ) ^ k) ^ (i - 1) / 6 = (T4.blockSize k i : ℝ) / 9 ∧
      9 * ∑ j ∈ Finset.Ico 1 i, T4.blockSize k j ≤ T4.blockSize k i := by sorry

end ChoresWMMS
