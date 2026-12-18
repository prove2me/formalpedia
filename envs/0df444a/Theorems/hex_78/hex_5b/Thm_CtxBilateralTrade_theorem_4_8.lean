-- Prove2me | Theorems.hex_78.hex_5b.Thm_CtxBilateralTrade_theorem_4_8
-- name    : CtxBilateralTrade.theorem_4_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:39.129184+00:00
-- url     : https://prove2.me/theorems/785b85b1-efa6-5861-8bbe-413a04bc1f6e
-- title:
--   Theorem 4.8 — one-bit GFT: expected regret O(d 6^d) with per-round budget balance
-- statement:
--   There is an absolute $C>0$ such that for every $d\ge1$ and horizon $T$ some randomized one-bit algorithm posts $p_t\le q_t$ at every round on every seed and every instance, and has, on every instance, integrable GFT regret with expectation $\mathbb E[R_T]\le C\,d\,6^d$.
--
--   Differences from the source:
--   - reading: regret O(d 6^d) (O-notation) → ∃ C > 0 chosen before d and T, and for every d ≥ 1 and every T: regret ≤ C·(d 6^d); reason: O(·) is an absolute constant uniform in d, T and the instance; the domain excludes only the boundary values where the logarithmic factors vanish (log 1 = 0, log log T ≤ 0 for T ≤ 2)
--   - encoding: rounds t = 1, …, T and an instance (s, b, x_1, …, x_T) → rounds t = 0, …, T−1 and an `Instance d` carrying an infinite context sequence in 𝔹 of which the first T are used; reason: index shift; every finite context sequence extends (e.g. by 0) and only the first T contexts enter the regret, so the instances are the same
--   - encoding: a randomized algorithm and the expectation over its randomness → `RandAlgorithm d F`: a probability space of seeds and, per seed, a deterministic algorithm whose prices are measurable in the seed for each fixed round and history; expectation is the Bochner integral over the seeds; reason: the measurability makes the regret a bounded measurable function of the seed, so the expectation is the genuine one (no junk value for non-integrable maps)
--   - encoding: per-round budget balance p_t ≤ q_t at every round → `BudgetBalanced`: (p_t, q_t) satisfies p_t ≤ q_t for every round t < T of the run on every instance (for a randomized algorithm, on every seed); reason: the paper's per-step notion (p. 6)
-- source:
--   Cosson, Fusco, Gupta, Leonardi, Paes Leme and Russo, Contextual Online Bilateral Trade, arXiv:2602.12903v1, Theorem 4.8, p. 13 (PDF p. 14)

import Definitions.hex_e9.hex_ae.Def_CtxBilateralTrade_Model_pricing

namespace CtxBilateralTrade

/-- arXiv:2602.12903v1, Theorem 4.8, p. 13: in the one-bit feedback model there is an
efficiency-maximizing (randomized) algorithm with regret `O(d 6^d)` that enforces per-round budget
balance. Budget balance holds on every seed; the regret bound is on the expectation over the
algorithm's randomness, for every (obliviously chosen) instance. -/
theorem theorem_4_8 :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ T : ℕ,
      ∃ A : RandAlgorithm d Bool, ∀ I : Instance d,
        (∀ ω, BudgetBalanced oneBit (A.alg ω) I T) ∧
          A.GftIntegrable oneBit I T ∧
          A.expGftRegret oneBit I T ≤ C * (d : ℝ) * (6 : ℝ) ^ d := by sorry

end CtxBilateralTrade
