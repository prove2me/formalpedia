-- Prove2me | Theorems.hex_9e.hex_29.Thm_AsymTradingProphets_lemma_3_3
-- name    : AsymTradingProphets.lemma_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:55:05.382226+00:00
-- url     : https://prove2.me/theorems/9e29557d-b442-5bc3-8371-580dc6401a89
-- title:
--   Lemma 3.3 — with B = B0 = 1 and (8), the solutions (y′, z′) of (10) and (y″, z″) of (11) are feasible for LPIID
-- statement:
--   Lemma 3.3 (arXiv:2607.01516v1, p. 18). With $B=B_0=1$ and an optimal solution $(y^*,z^*)$ of LPIID satisfying (8), the solutions $(y',z')$ of (10) and $(y'',z'')$ of (11) are feasible for LPIID.
--
--   Differences from the source:
--   - encoding: D has support size K: type k is (b(k), s(k)) with probability p(k) (p. 15) → FiniteTypeDist K: a PMF w on Fin K with w k ≠ 0 and pairwise distinct tuples (b(k), s(k)), b(k) ∈ ℝ ∪ {+∞}; reason: support of size K means K distinct tuples of positive probability; Algorithms 3 and 4 read the type off the tuple
--   - encoding: LPIID objective T Σ_k (s(k) y_k - b(k) z_k) with b(k) possibly +∞ → IIDFeasible adds z_k = 0 when b(k) = +∞, and the objective uses b(k) only where it is finite; reason: a buy at price +∞ is impossible (objective -∞); optimal solutions and every statement about them are unchanged
-- source:
--   arXiv:2607.01516v1, Lemma 3.3, p. 18 (PDF 18)

import Mathlib
import Definitions.hex_8c.hex_c3.Def_AsymTradingProphets_IID
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Lemma 3.3 (arXiv:2607.01516v1, p. 18). With `B = B0 = 1` and an optimal solution `(y*, z*)` of
`LPIID` satisfying (8), the solutions `(y', z')` of (10) and `(y'', z'')` of (11) are both feasible
for `LPIID`. -/
theorem lemma_3_3 {K : ℕ} (d : FiniteTypeDist K) (T : ℕ) (y z : Fin K → ℝ)
    (hopt : d.IIDOptimal T 1 1 y z) (h8 : Cond8 T 1 y z) :
    d.IIDFeasible T 1 1 (ySplit1 T y) zSplit1 ∧ d.IIDFeasible T 1 1 (ySplit2 T y) (zSplit2 z) := by sorry

end AsymTradingProphets
