-- Prove2me | Theorems.hex_9b.hex_09.Thm_AsymTradingProphets_lemma_2_5
-- name    : AsymTradingProphets.lemma_2_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:24.706995+00:00
-- url     : https://prove2.me/theorems/9b09a124-edf9-5421-ad1d-5f80a3c755de
-- title:
--   Lemma 2.5 — decomposition lemma: an optimal x* splits into x̃(1), x̃(2), x̃(3) with LP sum, a 1/2-algorithm for x̃(1) and 2.5-trades decompositions
-- statement:
--   Lemma 2.5 (arXiv:2607.01516v1, p. 9). If $x^*$ is an optimal solution of LPRelax, there are feasible $\tilde x^{(1)},\tilde x^{(2)},\tilde x^{(3)}$ with (i) $\mathrm{LP}(x^*)=\mathrm{LP}(\tilde x^{(1)})+\mathrm{LP}(\tilde x^{(2)})+\mathrm{LP}(\tilde x^{(3)})$, (ii) an online algorithm with expected profit at least $\tfrac12\mathrm{LP}(\tilde x^{(1)})$, and (iii) $2.5$-trades decompositions of $\tilde x^{(2)}$ and $\tilde x^{(3)}$.
--
--   Differences from the source:
--   - reading: Bernoulli Assumption (p. 6): request t is (b_t, s_t) w.p. p_t and (+∞, 0) otherwise; request 0 is (0, 0) with p_0 = 1 → BernoulliData: p_t ∈ [0,1] and real prices b_t, s_t on {0} ∪ [T] with p_0 = 1, b_0 = s_0 = 0; toInstance is the instance with B = B0 = 1 whose request t ∈ [T] (Lean index t - 1) has law Ber((b_t, s_t), (+∞, 0), p_t); reason: LPRelax's objective x_{i,j}(s_j - b_i) is real-valued, so the informative tuple has real prices; request 0 is the initial copy
--   - encoding: variables x_{i,j} for 0 ≤ i < j ≤ T → x : Fin (T+1) → Fin (T+1) → ℝ with x_{i,j} = 0 required for j ≤ i (part of LPFeasible); reason: Lean convention; same feasible set
--   - reading: (ii) 'an online algorithm obtaining an expected profit of 1/2 · LP(x̃(1))' → expected profit ≥ LP(x̃(1))/2; reason: the proof invokes a standard single-item prophet inequality algorithm, which guarantees at least 1/2; the proof of Theorem 1.2 only needs the lower bound
--   - encoding: randomized online algorithm that knows D_1..D_T and acts on past and current tuples, its past actions and its own randomness (p. 3) → OnlineAlgorithm: a seed ω ∼ ν on an arbitrary probability space, independent of the requests, and a decision rule act ω of the list of tuples seen so far and the current inventory; an unavailable action is executed as a skip; reason: Lean model of the paper's algorithm class; past actions are functions of the seed and the past tuples, and replacing unavailable actions by skips maps the class onto itself
--   - encoding: the algorithm achieves an expected profit → the algorithm's profit is integrable (its expectation exists) and its integral satisfies the bound; reason: the expected profit must exist; the conclusion only gets stronger
--   - generalization: standing convention T ≥ B0 = 1 (p. 3) → T = 0 allowed; reason: the convention is 'only for simplicity' (p. 3); with no request every quantity in the statement is 0, so the source's instances are a special case
-- source:
--   arXiv:2607.01516v1, Lemma 2.5, p. 9 (PDF 9)

import Mathlib
import Definitions.hex_29.hex_38.Def_AsymTradingProphets_LPRelax
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Lemma 2.5 (decomposition lemma; arXiv:2607.01516v1, p. 9). If `x*` is an optimal solution of
`LPRelax`, there are three feasible solutions `x̃(1), x̃(2), x̃(3)` such that (i)
`LP(x*) = LP(x̃(1)) + LP(x̃(2)) + LP(x̃(3))`, (ii) some online algorithm obtains an expected
profit of (at least) `LP(x̃(1)) / 2`, and (iii) both `x̃(2)` and `x̃(3)` admit a `2.5`-trades
decomposition. -/
theorem lemma_2_5 {T : ℕ} (d : BernoulliData T) (xstar : LPVar T) (hopt : LPOptimal d xstar) :
    ∃ x1 x2 x3 : LPVar T, LPFeasible d x1 ∧ LPFeasible d x2 ∧ LPFeasible d x3 ∧
      LPObj d xstar = LPObj d x1 + LPObj d x2 + LPObj d x3 ∧
      (∃ A : OnlineAlgorithm, A.IntegrableFrom d.toInstance 1 ∧
        (1 / 2 : ℝ) * LPObj d x1 ≤ A.expectedProfit d.toInstance) ∧
      AdmitsMTradesDecomposition d x2 (5 / 2) ∧ AdmitsMTradesDecomposition d x3 (5 / 2) := by sorry

end AsymTradingProphets
