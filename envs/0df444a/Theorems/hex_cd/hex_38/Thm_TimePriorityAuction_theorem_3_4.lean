-- Prove2me | Theorems.hex_cd.hex_38.Thm_TimePriorityAuction_theorem_3_4
-- name    : TimePriorityAuction.theorem_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:18:13.949929+00:00
-- url     : https://prove2.me/theorems/cd38b36d-8b64-5f00-8115-38e591874334
-- title:
--   Theorem 3.4 — a time-priority auction strictly lowers total latency investment, K*_A < K*
-- statement:
--   Theorem 3.4 (arXiv:2512.10094v3, p. 12). Let $N\ge3$, $V,\lambda,T>0$ and let $C$ satisfy Assumption 1. Traders invest less into latency technology under a time-priority auction than without such an auction: for every symmetric equilibrium $k^*$ of the baseline contest and every symmetric equilibrium $(k_l^*,k_w^*)$ of the latency race subgame, $K_A^*=k_w^*+(N-1)k_l^*<K^*=Nk^*$.
--
--   Differences from the source:
--   - generalization: Assumption 1 (p. 9) also requires 'if C is not linear, then C'(0) is sufficiently small' → IsLatencyCost: only bullets 1-2 (C ≥ 0 on [0,∞), twice differentiable, strictly increasing, convex, log-convex C'); reason: the third bullet is never quantified and the proofs (PDF 33-39) do not use it; every cost satisfying all of Assumption 1 satisfies bullets 1-2, so the paper's statement is the special case
--   - reading: K*_A < K* for the equilibria (unique by Propositions 3.1, 3.2) → for every symmetric baseline equilibrium k and every symmetric race equilibrium (kl, kw); reason: equivalent given the existence and uniqueness of Propositions 3.1-3.2 (milestones); avoids a choice function
--   - reading: λ and the time advantage T are not given a sign in the statement; exp(−k_w λT) ∈ [0,1] (p. 10) → 0 < λ and 0 < T; reason: λ > 0 is the exponential rate (p. 13); at T = 0 the subgame is the baseline contest and k*_l = k*_w, so the strict claims need T > 0; the proofs use k*_w λT > 0 (PDF 38)
--   - encoding: Tullock ratio k_i/(k_i + Σ k_{-i}) undefined when all efforts are 0 → Lean's x/0 = 0 in every payoff ratio; reason: the all-zero profile is never an equilibrium under this convention (a deviation to small k > 0 is profitable), so the equilibria are those of the paper
--   - encoding: C : R+ → R+, twice differentiable → C : ℝ → ℝ with every condition stated on [0, ∞) and derivatives within [0, ∞) (one-sided at 0); reason: only the values of C on [0, ∞) enter the payoffs and the equilibrium conditions; same instances
--   - encoding: symmetric NE (k*_l, k*_w) of the latency race subgame after the auction → IsSymRaceNE: for every winner identity w, 'w plays kw, all others kl' is a pure NE with deviations to any effort ≥ 0; reason: the subgame is symmetric under relabelling, so this is the same equilibrium notion
-- source:
--   arXiv:2512.10094v3, Theorem 3.4, p. 12

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_bd.hex_62.Def_TimePriorityAuction_IsLatencyCost
import Definitions.hex_b2.hex_24.Def_TimePriorityAuction_baselinePayoff
import Definitions.hex_42.hex_74.Def_TimePriorityAuction_racePayoff

set_option autoImplicit false

namespace TimePriorityAuction

/-- **Theorem 3.4** (arXiv:2512.10094v3, p. 12). Traders invest less into latency technology
under a time-priority auction than without such an auction: `K*_A = k*_w + (N − 1) k*_l` is
strictly smaller than `K* = N k*`, for every symmetric equilibrium `k*` of the baseline contest and
every symmetric equilibrium `(k*_l, k*_w)` of the latency race subgame (both exist and are unique
by Propositions 3.1 and 3.2). -/
theorem theorem_3_4 (N : ℕ) (hN : 3 ≤ N) (V lam T : ℝ) (hV : 0 < V) (hlam : 0 < lam)
    (hT : 0 < T) (C : ℝ → ℝ) (hC : IsLatencyCost C) (k kl kw : ℝ)
    (hk : IsSymBaselineNE N V C k) (hrace : IsSymRaceNE N V lam T C kl kw) :
    kw + ((N : ℝ) - 1) * kl < (N : ℝ) * k := by sorry

end TimePriorityAuction
