-- Prove2me | Theorems.hex_7e.hex_e5.Thm_AsymTradingProphets_lemma_2_3
-- name    : AsymTradingProphets.lemma_2_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:12.817482+00:00
-- url     : https://prove2.me/theorems/7ee560db-9d75-5cae-8eb2-f71e693b8c3e
-- title:
--   Lemma 2.3 — an m-trades solution on [l, r] yields an online algorithm keeping the 1/2 holding probability and earning exactly LP(x)/(4m)
-- statement:
--   Lemma 2.3 (arXiv:2607.01516v1, p. 8). Let $x$ be an $m$-trades solution for $[\ell,r]$. There is an online algorithm, acting only on requests $\ell,\dots,r$, such that when it holds a copy with probability exactly $1/2$ before request $\ell$, (i) it holds a copy with probability exactly $1/2$ after servicing request $r$, and (ii) its expected profit is exactly $\mathrm{LP}(x)/(4m)$.
--
--   Differences from the source:
--   - reading: Bernoulli Assumption (p. 6): request t is (b_t, s_t) w.p. p_t and (+∞, 0) otherwise; request 0 is (0, 0) with p_0 = 1 → BernoulliData: p_t ∈ [0,1] and real prices b_t, s_t on {0} ∪ [T] with p_0 = 1, b_0 = s_0 = 0; toInstance is the instance with B = B0 = 1 whose request t ∈ [T] (Lean index t - 1) has law Ber((b_t, s_t), (+∞, 0), p_t); reason: LPRelax's objective x_{i,j}(s_j - b_i) is real-valued, so the informative tuple has real prices; request 0 is the initial copy
--   - encoding: variables x_{i,j} for 0 ≤ i < j ≤ T → x : Fin (T+1) → Fin (T+1) → ℝ with x_{i,j} = 0 required for j ≤ i (part of LPFeasible); reason: Lean convention; same feasible set
--   - reading: 'if the algorithm holds a copy with probability exactly 0.5 before request l' (Lemma 2.3) / the algorithm of the proof of Corollary 2.4, which first keeps the initial copy w.p. 1/2 → half start: the run starts with inventory 1 or 0 with probability 1/2 each, independently of the seed and of the requests (halfStartProfit, halfStartHoldProb); reason: the copy held before the first request of the algorithm is the only state it inherits; discarding the initial copy w.p. 1/2 is how the paper's proof of Corollary 2.4 (and line 2 of Algorithm 4) creates this start
--   - reading: 'there exists an online algorithm … before request ℓ arrives … after servicing request r' → the algorithm skips every request outside [ℓ, r]; reason: the algorithm of the lemma (Algorithm 5) acts on requests ℓ..r only; the conclusion only gets stronger
--   - encoding: randomized online algorithm that knows D_1..D_T and acts on past and current tuples, its past actions and its own randomness (p. 3) → OnlineAlgorithm: a seed ω ∼ ν on an arbitrary probability space, independent of the requests, and a decision rule act ω of the list of tuples seen so far and the current inventory; an unavailable action is executed as a skip; reason: Lean model of the paper's algorithm class; past actions are functions of the seed and the past tuples, and replacing unavailable actions by skips maps the class onto itself
--   - encoding: the algorithm achieves an expected profit → the algorithm's profit is integrable (its expectation exists) and its integral satisfies the bound; reason: the expected profit must exist; the conclusion only gets stronger
--   - generalization: standing convention T ≥ B0 = 1 (p. 3) → T = 0 allowed; reason: the convention is 'only for simplicity' (p. 3); with no request every quantity in the statement is 0, so the source's instances are a special case
-- source:
--   arXiv:2607.01516v1, Lemma 2.3, p. 8 (PDF 8)

import Mathlib
import Definitions.hex_29.hex_38.Def_AsymTradingProphets_LPRelax
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Lemma 2.3 (m-trades lemma; arXiv:2607.01516v1, pp. 8-9). Let `x` be an `m`-trades solution
for `[l, r]`. There is an online algorithm, acting only on the requests `l, …, r`, such that, if it
holds a copy with probability exactly `1/2` before request `l` (the half start), then (i) it holds a
copy with probability exactly `1/2` after servicing request `r`, and (ii) its expected profit is
exactly `LP(x) / (4m)`. -/
theorem lemma_2_3 {T : ℕ} (d : BernoulliData T) (x : LPVar T) (l r : ℕ) (m : ℝ)
    (hx : IsMTradesSolution d x l r m) :
    ∃ A : OnlineAlgorithm,
      (∀ ω h inv, (h.length < l ∨ r < h.length) → A.act ω h inv = Action.skip) ∧
      A.IntegrableFrom d.toInstance 1 ∧ A.IntegrableFrom d.toInstance 0 ∧
      A.halfStartHoldProb d.toInstance r = 1 / 2 ∧
      A.halfStartProfit d.toInstance = LPObj d x / (4 * m) := by sorry

end AsymTradingProphets
