-- Prove2me | Theorems.hex_b0.hex_ba.Thm_AsymTradingProphets_lemma_3_4
-- name    : AsymTradingProphets.lemma_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:55:16.4946+00:00
-- url     : https://prove2.me/theorems/b0ba7560-2dcf-5c8b-bd2b-2e77cee7535e
-- title:
--   Lemma 3.4 — with B = B0 = 1 and (8), rounding (y′, z′) gives an online algorithm with expected profit at least LP(y′, z′)/2
-- statement:
--   Lemma 3.4 (arXiv:2607.01516v1, p. 18). With $B=B_0=1$ and an optimal solution $(y^*,z^*)$ of LPIID satisfying (8), some online algorithm on the i.i.d. instance has expected profit at least $\tfrac12\mathrm{LP}(y',z')$.
--
--   Differences from the source:
--   - encoding: D has support size K: type k is (b(k), s(k)) with probability p(k) (p. 15) → FiniteTypeDist K: a PMF w on Fin K with w k ≠ 0 and pairwise distinct tuples (b(k), s(k)), b(k) ∈ ℝ ∪ {+∞}; reason: support of size K means K distinct tuples of positive probability; Algorithms 3 and 4 read the type off the tuple
--   - encoding: LPIID objective T Σ_k (s(k) y_k - b(k) z_k) with b(k) possibly +∞ → IIDFeasible adds z_k = 0 when b(k) = +∞, and the objective uses b(k) only where it is finite; reason: a buy at price +∞ is impossible (objective -∞); optimal solutions and every statement about them are unchanged
--   - reading: 'an algorithm that rounds solution (y′, z′) to get an expected profit of 1/2 · LP(y′, z′)' → ∃ online algorithm with expected profit ≥ LP(y′, z′)/2; reason: the proof's independent rounding gets at least (1 - 1/e) LP(y′, z′) ≥ LP(y′, z′)/2; the proof of Theorem 1.3 only needs the lower bound
--   - encoding: randomized online algorithm that knows D_1..D_T and acts on past and current tuples, its past actions and its own randomness (p. 3) → OnlineAlgorithm: a seed ω ∼ ν on an arbitrary probability space, independent of the requests, and a decision rule act ω of the list of tuples seen so far and the current inventory; an unavailable action is executed as a skip; reason: Lean model of the paper's algorithm class; past actions are functions of the seed and the past tuples, and replacing unavailable actions by skips maps the class onto itself
--   - encoding: the algorithm achieves an expected profit → the algorithm's profit is integrable (its expectation exists) and its integral satisfies the bound; reason: the expected profit must exist; the conclusion only gets stronger
-- source:
--   arXiv:2607.01516v1, Lemma 3.4, p. 18 (PDF 18)

import Mathlib
import Definitions.hex_8c.hex_c3.Def_AsymTradingProphets_IID
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Lemma 3.4 (arXiv:2607.01516v1, p. 18). With `B = B0 = 1` and an optimal solution `(y*, z*)` of
`LPIID` satisfying (8), some online algorithm (rounding `(y', z')`) obtains an expected profit of
(at least) `LP(y', z') / 2` on the i.i.d. instance. -/
theorem lemma_3_4 {K : ℕ} (d : FiniteTypeDist K) (T : ℕ) (y z : Fin K → ℝ)
    (hopt : d.IIDOptimal T 1 1 y z) (h8 : Cond8 T 1 y z) :
    ∃ A : OnlineAlgorithm, A.IntegrableFrom (d.iidInstance T 1 1 le_rfl le_rfl) 1 ∧
      (1 / 2 : ℝ) * d.IIDLP T (ySplit1 T y) zSplit1 ≤
        A.expectedProfit (d.iidInstance T 1 1 le_rfl le_rfl) := by sorry

end AsymTradingProphets
