-- Prove2me | Theorems.hex_94.hex_ec.Thm_ChoresWMMS_T_well_defined
-- name    : ChoresWMMS.T_well_defined
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:55:48.487466+00:00
-- url     : https://prove2.me/theorems/94ec99c4-df38-51d3-81f6-7b2b54644fe0
-- title:
--   Theorem 4 instance: $T_i,T_i'$ well defined for all $i\ge2$ ($9\sum_{j<i}m_j\le m_i$, $|T_i|>0$)
-- statement:
--   This shows that the sets $T_i$ and $T_i'$ in the instance of Theorem 4 are well defined for every block $i\ge2$ (Section 5.1), including $i=k$.
--
--   In the instance of Theorem 4, $\Delta=2^k$, $n_i=\Delta^{i-1}$, $m_1=1$ and $m_i=\frac32\Delta^{i-1}$ for $i\ge2$. The set $T_i\subseteq M_i^1$ has
--   $$|T_i|=\tfrac13m_i-(m_1+\dots+m_{i-1}),\qquad |M_i^1|=\tfrac13m_i=\tfrac12n_i,$$
--   and $T_i'=M_i^1\setminus T_i$. If $k\ge4$, then for every $i\ge2$:
--
--   1. $9\,(m_1+\dots+m_{i-1})\le m_i$;
--   2. $m_1+\dots+m_{i-1}\le\frac12n_i=|M_i^1|$, so the subtraction defining $|T_i|$ does not truncate;
--   3. $|T_i|+(m_1+\dots+m_{i-1})=\frac12n_i$, i.e. $|T_i'|=m_1+\dots+m_{i-1}$ and $|B_i|=|M_1\cup\dots\cup M_{i-1}|+|T_i|=\frac12n_i$;
--   4. $|T_i|>0$.
--
--   The paper says "Note that $T_i$ and $T_i'$ are well defined because of Inequality 3". However, Inequality 3 is stated only for $2\le i\le k-1$, while $T_i$ is used for all $2\le i\le k$. Item 1 extends the needed bound to every $i\ge2$, including $i=k$. The hypothesis $k\ge4$ holds in Theorem 4, since $k>4/\epsilon^2>4$.
--
--   **Formalization Note** $m_i$ is `T4.blockSize k i` and $|T_i|$ is `T4.tSize k i`. The latter is defined with natural-number subtraction, so item 2 is what makes it the intended difference.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 5.1, p. 16: 'For i > 1, let T_i be an arbitrary subset of M^1_i with |T_i| = m_i/3 - (m_1 + ... + m_{i-1}) and let T'_i = M^1_i \ T_i. Note that T_i and T'_i are well defined because of Inequality 3.' (Inequality (3) is stated for 2 <= i <= k-1)

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem T_well_defined (k : ℕ) (hk : 4 ≤ k) (i : ℕ) (hi2 : 2 ≤ i) :
    9 * ∑ j ∈ Ico 1 i, T4.blockSize k j ≤ T4.blockSize k i ∧
    ∑ j ∈ Ico 1 i, T4.blockSize k j ≤ (2 ^ k) ^ (i - 1) / 2 ∧
    T4.tSize k i + ∑ j ∈ Ico 1 i, T4.blockSize k j = (2 ^ k) ^ (i - 1) / 2 ∧
    0 < T4.tSize k i := by sorry

end ChoresWMMS
