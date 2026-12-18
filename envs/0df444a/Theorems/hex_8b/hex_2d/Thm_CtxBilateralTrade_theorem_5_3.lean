-- Prove2me | Theorems.hex_8b.hex_2d.Thm_CtxBilateralTrade_theorem_5_3
-- name    : CtxBilateralTrade.theorem_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:34:56.075488+00:00
-- url     : https://prove2.me/theorems/8b2d21a3-93a6-5aef-9aae-56c07fe29790
-- title:
--   Theorem 5.3 — two-bit profit: regret O(d log log T + d log d) with per-round budget balance
-- statement:
--   There is an absolute $C>0$ such that for every $d\ge2$ and $T\ge3$ some deterministic two-bit algorithm posts $p_t\le q_t$ at every round of every run and has profit regret $\sum_{t<T}(b_t-s_t)^+-\sum_{t<T}\mathrm{Profit}_t(p_t,q_t)\le C(d\log\log T+d\log d)$ on every instance.
--
--   Differences from the source:
--   - reading: regret O(d log log T + d log d) (O-notation) → ∃ C > 0 chosen before d and T, and for every d ≥ 2 and T ≥ 3: regret ≤ C·(d log log T + d log d); reason: O(·) is an absolute constant uniform in d, T and the instance; the domain excludes only the boundary values where the logarithmic factors vanish (log 1 = 0, log log T ≤ 0 for T ≤ 2)
--   - generalization: there exists an (possibly randomized) algorithm with worst-case expected regret bounded → there exists a deterministic algorithm whose regret bound holds on every run (every instance, pathwise); reason: the paper's Algorithm 3 is deterministic (p. 2); a deterministic algorithm is a randomized one with a one-point seed space, so the Lean statement specializes to the source
--   - encoding: rounds t = 1, …, T and an instance (s, b, x_1, …, x_T) → rounds t = 0, …, T−1 and an `Instance d` carrying an infinite context sequence in 𝔹 of which the first T are used; reason: index shift; every finite context sequence extends (e.g. by 0) and only the first T contexts enter the regret, so the instances are the same
--   - encoding: an algorithm whose prices may depend on past contexts, past prices, past feedback and the current context → `DetAlgorithm d F`: round-t prices are a function of x_0, …, x_t and the feedback of rounds 0, …, t−1; reason: a deterministic algorithm's own past prices are functions of that history, so the class is the same
--   - encoding: per-round budget balance p_t ≤ q_t at every round → `BudgetBalanced`: (p_t, q_t) satisfies p_t ≤ q_t for every round t < T of the run on every instance (for a randomized algorithm, on every seed); reason: the paper's per-step notion (p. 6)
-- source:
--   Cosson, Fusco, Gupta, Leonardi, Paes Leme and Russo, Contextual Online Bilateral Trade, arXiv:2602.12903v1, Theorem 5.3, p. 16 (PDF p. 17)

import Definitions.hex_e9.hex_ae.Def_CtxBilateralTrade_Model_pricing

namespace CtxBilateralTrade

/-- arXiv:2602.12903v1, Theorem 5.3, p. 16: in the two-bit feedback model there is a
profit-maximizing algorithm with regret `O(d log log T + d log d)` that enforces per-round budget
balance (absolute constant; deterministic algorithm; every instance). -/
theorem theorem_5_3 :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ T : ℕ, 3 ≤ T →
      ∃ A : DetAlgorithm d (Bool × Bool), ∀ I : Instance d,
        BudgetBalanced twoBit A I T ∧
          profitRegret twoBit A I T ≤
            C * ((d : ℝ) * Real.log (Real.log T) + (d : ℝ) * Real.log d) := by sorry

end CtxBilateralTrade
