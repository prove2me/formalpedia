-- Prove2me | Theorems.hex_6b.hex_77.Thm_CountingLinExt33_eq_7_sum
-- name    : CountingLinExt33.eq_7_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:20:36.139455+00:00
-- url     : https://prove2.me/theorems/6b77bcb7-ffcc-50ef-8072-30a8cf1d8ddf
-- title:
--   (7) — $\sum_{m_0+\dots+m_s=b}\prod_{i=0}^{s}(m_i+1)=\binom{b+2s+1}{2s+1}$ and the comparison with $(m_0+1)\prod(m_i+2)$
-- statement:
--   For all integers $b,s\ge 0$, with sums over nonnegative integer tuples $(m_0,\dots,m_s)$ summing to $b$:
--   $$\sum_{m_0+\dots+m_s=b}(m_0+1)\prod_{i=1}^{s}(m_i+2)\ \le\ 2^{s}\sum_{m_0+\dots+m_s=b}\ \prod_{i=0}^{s}(m_i+1),$$
--   $$\sum_{m_0+\dots+m_s=b}\ \prod_{i=0}^{s}(m_i+1)=\binom{b+2s+1}{2s+1}.$$
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), equation (7), p. 6 (second line and the equality)

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem eq_7_sum (b s : ℕ) :
    stateSum b s ≤ 2 ^ s * ∑ m ∈ Finset.Nat.antidiagonalTuple (s + 1) b, ∏ i, (m i + 1) ∧
    ∑ m ∈ Finset.Nat.antidiagonalTuple (s + 1) b, ∏ i, (m i + 1)
      = Nat.choose (b + 2 * s + 1) (2 * s + 1) := by sorry

end CountingLinExt33
