-- Prove2me | Theorems.hex_ad.hex_26.Thm_SparseTCount_fact_2_13
-- name    : SparseTCount.fact_2_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:56.165942+00:00
-- url     : https://prove2.me/theorems/ad26de2a-98a0-5834-8535-37e191c97bf3
-- title:
--   Fact 2.13 — $\log_2\binom Nr=r\log_2(N/r)+O(r)$
-- statement:
--   There is an absolute constant $C$ such that for all integers $1\le r\le N$,
--   $$\Big|\log_2\binom Nr-r\log_2\frac Nr\Big|\ \le\ C\,r .$$
--
--   This estimate converts counts of supports into the $s\log(2^{n+1}/s)$ terms of the sparse bounds.
--
--   Differences from the source:
--   - reading: log (N choose r) = r log(N/r) + O(r) → |log₂ (N choose r) − r log₂(N/r)| ≤ C r with an absolute C; reason: a two-sided O(r) with the paper's base-2 logarithm; the base only rescales C
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Fact 2.13, p. 14

import Mathlib

namespace SparseTCount

/-- Fact 2.13 (arXiv:2607.28260v2, p. 14). For integers `1 ≤ r ≤ N`,
`log₂ (N choose r) = r log₂(N/r) + O(r)`, with an absolute constant in the `O(r)`. -/
theorem fact_2_13 :
    ∃ C : ℝ, ∀ N r : ℕ, 1 ≤ r → r ≤ N →
      |Real.logb 2 (N.choose r) - r * Real.logb 2 ((N : ℝ) / r)| ≤ C * r := by sorry

end SparseTCount
