-- Prove2me | Theorems.hex_7e.hex_b8.Thm_TimePriorityAuction_proposition_3_2
-- name    : TimePriorityAuction.proposition_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:18:12.461684+00:00
-- url     : https://prove2.me/theorems/7eb8373d-09fe-5452-a525-53ec6b55fab7
-- title:
--   Proposition 3.2 — unique symmetric race equilibrium with 0 < k*_l < k*_w and −C(0) < u*_l < u*_w (corrected lower bound)
-- statement:
--   Proposition 3.2 (arXiv:2512.10094v3, p. 11). Let $N\ge3$, $V,\lambda,T>0$ and let $C$ satisfy Assumption 1. There exists a unique symmetric pure-strategy Nash equilibrium $(k_l^*,k_w^*)$ in the latency race subgame, and it satisfies $0<k_l^*<k_w^*$. Moreover the loser and winner equilibrium continuation payoffs satisfy $-C(0)<u_l^*<u_w^*$. The printed lower bound $0<u_l^*$ is the normalized-cost special case $C(0)=0$.
--
--   Differences from the source:
--   - generalization: Assumption 1 (p. 9) also requires 'if C is not linear, then C'(0) is sufficiently small' → IsLatencyCost: only bullets 1-2 (C ≥ 0 on [0,∞), twice differentiable, strictly increasing, convex, log-convex C'); reason: the third bullet is never quantified and the proofs (PDF 33-39) do not use it; every cost satisfying all of Assumption 1 satisfies bullets 1-2, so the paper's statement is the special case
--   - correction: 0 < u*_l for every C : R+ → R+ of Assumption 1 → −C(0) < u*_l (and still u*_l < u*_w); reason: the printed proof compares the interior best response with effort 0 but silently writes u_l(0)=0, whereas the model gives u_l(0)=−C(0). Counterexample: V = 1 and C(k) = εk + 1 with any sufficiently small ε > 0 allowed by Assumption 1; the equilibrium is unchanged by the additive constant and u*_l < 0 because the gross win payoff is < 1. Strict concavity and k*_l > 0 give the corrected bound u*_l > u_l(0)=−C(0). Excluded cases: none; when C(0)=0 this specializes to the printed bound
--   - reading: λ and the time advantage T are not given a sign in the statement; exp(−k_w λT) ∈ [0,1] (p. 10) → 0 < λ and 0 < T; reason: λ > 0 is the exponential rate (p. 13); at T = 0 the subgame is the baseline contest and k*_l = k*_w, so the strict claims need T > 0; the proofs use k*_w λT > 0 (PDF 38)
--   - encoding: Tullock ratio k_i/(k_i + Σ k_{-i}) undefined when all efforts are 0 → Lean's x/0 = 0 in every payoff ratio; reason: the all-zero profile is never an equilibrium under this convention (a deviation to small k > 0 is profitable), so the equilibria are those of the paper
--   - encoding: C : R+ → R+, twice differentiable → C : ℝ → ℝ with every condition stated on [0, ∞) and derivatives within [0, ∞) (one-sided at 0); reason: only the values of C on [0, ∞) enter the payoffs and the equilibrium conditions; same instances
--   - encoding: symmetric NE (k*_l, k*_w) of the latency race subgame after the auction → IsSymRaceNE: for every winner identity w, 'w plays kw, all others kl' is a pure NE with deviations to any effort ≥ 0; reason: the subgame is symmetric under relabelling, so this is the same equilibrium notion
-- source:
--   arXiv:2512.10094v3, Proposition 3.2, p. 11

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_bd.hex_62.Def_TimePriorityAuction_IsLatencyCost
import Definitions.hex_42.hex_74.Def_TimePriorityAuction_racePayoff

set_option autoImplicit false

namespace TimePriorityAuction

/-- **Proposition 3.2** (arXiv:2512.10094v3, p. 11). The latency race subgame has a unique
symmetric pure-strategy Nash equilibrium `(k*_l, k*_w)`; it satisfies `0 < k*_l < k*_w`, its
    continuation payoffs satisfy `−C(0) < u*_l < u*_w`.  The printed lower bound `0 < u*_l`
    is the normalized-cost special case `C 0 = 0`.
Atoms: (exists-unique) `∃!`; (effort-order) `0 < kl ∧ kl < kw`; (payoff-order) `u_l < u_w` and,
    under the correction, `−C 0 < u_l`. -/
theorem proposition_3_2 (N : ℕ) (hN : 3 ≤ N) (V lam T : ℝ) (hV : 0 < V) (hlam : 0 < lam)
    (hT : 0 < T) (C : ℝ → ℝ) (hC : IsLatencyCost C) :
    (∃! p : ℝ × ℝ, IsSymRaceNE N V lam T C p.1 p.2) ∧
    ∀ kl kw : ℝ, IsSymRaceNE N V lam T C kl kw →
      (0 < kl ∧ kl < kw) ∧
      raceLoserValue N V lam T C kl kw < raceWinnerValue N V lam T C kl kw ∧
          -C 0 < raceLoserValue N V lam T C kl kw := by sorry

end TimePriorityAuction
