-- Prove2me | Theorems.hex_5b.hex_ed.Thm_TimePriorityAuction_proposition_3_3
-- name    : TimePriorityAuction.proposition_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:37.011916+00:00
-- url     : https://prove2.me/theorems/5bedfa29-a37d-5eff-8fbc-363842045016
-- title:
--   Proposition 3.3 — (u*_w − u*_l, k*_l, k*_w) is the unique symmetric subgame-perfect equilibrium of the full game
-- statement:
--   Proposition 3.3 (arXiv:2512.10094v3, p. 11). Let $N\ge3$, $V,\lambda,T>0$ and let $C$ satisfy Assumption 1. Let $b^*=u_w^*-u_l^*$. Then $(b^*,k_l^*,k_w^*)$ is the unique symmetric subgame-perfect Nash equilibrium of the full auction-submission sequential game: there is exactly one symmetric subgame-perfect equilibrium $(b,k_l,k_w)$, its efforts form a symmetric equilibrium of the latency race subgame and its bid is $u_w-u_l$ at those efforts.
--
--   Differences from the source:
--   - generalization: Assumption 1 (p. 9) also requires 'if C is not linear, then C'(0) is sufficiently small' → IsLatencyCost: only bullets 1-2 (C ≥ 0 on [0,∞), twice differentiable, strictly increasing, convex, log-convex C'); reason: the third bullet is never quantified and the proofs (PDF 33-39) do not use it; every cost satisfying all of Assumption 1 satisfies bullets 1-2, so the paper's statement is the special case
--   - encoding: full two-stage auction-submission game and its symmetric SPNE → IsSymSPNE: race equilibrium for every winner identity, plus all bidding b ≥ 0 a NE of the second-price auction with payoffs u_w − price / u_l; reason: the reduced form used by the proof (pp. 36-37)
--   - encoding: sealed-bid second-price auction, uniform tie-breaking (p. 36) → gspPayoff with one slot: average over bid-consistent rankings drawn uniformly; reason: uniform random ranking among tied bidders is uniform tie-breaking; bids in [0, ∞)
--   - reading: λ and the time advantage T are not given a sign in the statement; exp(−k_w λT) ∈ [0,1] (p. 10) → 0 < λ and 0 < T; reason: λ > 0 is the exponential rate (p. 13); at T = 0 the subgame is the baseline contest and k*_l = k*_w, so the strict claims need T > 0; the proofs use k*_w λT > 0 (PDF 38)
--   - encoding: Tullock ratio k_i/(k_i + Σ k_{-i}) undefined when all efforts are 0 → Lean's x/0 = 0 in every payoff ratio; reason: the all-zero profile is never an equilibrium under this convention (a deviation to small k > 0 is profitable), so the equilibria are those of the paper
--   - encoding: C : R+ → R+, twice differentiable → C : ℝ → ℝ with every condition stated on [0, ∞) and derivatives within [0, ∞) (one-sided at 0); reason: only the values of C on [0, ∞) enter the payoffs and the equilibrium conditions; same instances
-- source:
--   arXiv:2512.10094v3, Proposition 3.3, p. 11

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_bd.hex_62.Def_TimePriorityAuction_IsLatencyCost
import Definitions.hex_42.hex_74.Def_TimePriorityAuction_racePayoff
import Definitions.hex_86.hex_0c.Def_TimePriorityAuction_gspPayoff
import Definitions.hex_7b.hex_af.Def_TimePriorityAuction_IsSymSPNE

set_option autoImplicit false

namespace TimePriorityAuction

/-- **Proposition 3.3** (arXiv:2512.10094v3, p. 11). With `b* = u*_w − u*_l`, the profile
`(b*, k*_l, k*_w)` is the unique symmetric subgame-perfect Nash equilibrium of the full
auction-submission game: there is exactly one symmetric SPNE `(b, kl, kw)`, its efforts are a
symmetric equilibrium of the latency race subgame, and its bid is `u_w − u_l` at those efforts. -/
theorem proposition_3_3 (N : ℕ) (hN : 3 ≤ N) (V lam T : ℝ) (hV : 0 < V) (hlam : 0 < lam)
    (hT : 0 < T) (C : ℝ → ℝ) (hC : IsLatencyCost C) :
    (∃! p : ℝ × ℝ × ℝ, IsSymSPNE N V lam T C p.1 p.2.1 p.2.2) ∧
    ∀ b kl kw : ℝ, IsSymSPNE N V lam T C b kl kw →
      IsSymRaceNE N V lam T C kl kw ∧
      b = raceWinnerValue N V lam T C kl kw - raceLoserValue N V lam T C kl kw := by sorry

end TimePriorityAuction
