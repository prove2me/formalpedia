-- Prove2me | Theorems.hex_8f.hex_37.Thm_CtxBilateralTrade_theorem_5_5
-- name    : CtxBilateralTrade.theorem_5_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:34:19.266504+00:00
-- url     : https://prove2.me/theorems/8f37f257-3acd-57be-b54a-52b3c2712349
-- title:
--   Theorem 5.5 — one-bit profit: regret O(d log log T + d log d) and negative profit O(d log d)
-- statement:
--   There is an absolute $C>0$ such that for every $d\ge2$ and $T\ge3$ some deterministic one-bit algorithm has, on every instance, profit regret at most $C(d\log\log T+d\log d)$ and negative profit $\sum_{t<T}\max\{0,-\mathrm{Profit}_t(p_t,q_t)\}$ at most $C\,d\log d$.
--
--   Differences from the source:
--   - reading: regret O(d log log T + d log d) (O-notation) → ∃ C > 0 chosen before d and T, and for every d ≥ 2 and T ≥ 3: regret ≤ C·(d log log T + d log d); reason: O(·) is an absolute constant uniform in d, T and the instance; the domain excludes only the boundary values where the logarithmic factors vanish (log 1 = 0, log log T ≤ 0 for T ≤ 2)
--   - generalization: there exists an (possibly randomized) algorithm with worst-case expected regret bounded → there exists a deterministic algorithm whose regret bound holds on every run (every instance, pathwise); reason: the paper's one-bit variant of Algorithm 3 (Section 5.2) is deterministic (p. 2); a deterministic algorithm is a randomized one with a one-point seed space, so the Lean statement specializes to the source
--   - encoding: rounds t = 1, …, T and an instance (s, b, x_1, …, x_T) → rounds t = 0, …, T−1 and an `Instance d` carrying an infinite context sequence in 𝔹 of which the first T are used; reason: index shift; every finite context sequence extends (e.g. by 0) and only the first T contexts enter the regret, so the instances are the same
--   - encoding: an algorithm whose prices may depend on past contexts, past prices, past feedback and the current context → `DetAlgorithm d F`: round-t prices are a function of x_0, …, x_t and the feedback of rounds 0, …, t−1; reason: a deterministic algorithm's own past prices are functions of that history, so the class is the same
-- source:
--   Cosson, Fusco, Gupta, Leonardi, Paes Leme and Russo, Contextual Online Bilateral Trade, arXiv:2602.12903v1, Theorem 5.5, p. 17 (PDF p. 18)

import Definitions.hex_e9.hex_ae.Def_CtxBilateralTrade_Model_pricing

namespace CtxBilateralTrade

/-- arXiv:2602.12903v1, Theorem 5.5, p. 17: in the one-bit feedback model there is a
profit-maximizing algorithm with regret `O(d log log T + d log d)` whose negative profit is at
most `O(d log d)` (one deterministic algorithm, both bounds on every instance). -/
theorem theorem_5_5 :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ T : ℕ, 3 ≤ T →
      ∃ A : DetAlgorithm d Bool, ∀ I : Instance d,
        profitRegret oneBit A I T ≤
            C * ((d : ℝ) * Real.log (Real.log T) + (d : ℝ) * Real.log d) ∧
          negativeProfit oneBit A I T ≤ C * (d : ℝ) * Real.log d := by sorry

end CtxBilateralTrade
