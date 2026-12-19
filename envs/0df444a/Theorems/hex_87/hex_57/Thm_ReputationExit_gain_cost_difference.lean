-- Prove2me | Theorems.hex_87.hex_57.Thm_ReputationExit_gain_cost_difference
-- name    : ReputationExit.gain_cost_difference
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:34:32.60817+00:00
-- url     : https://prove2.me/theorems/8757138a-374c-536b-baf7-75f9f7cc4530
-- title:
--   Gain from attacking is affine in the cost: $U(c',x,y)-U(c,x,y)=(c'-c)[F_\theta(\hat\theta(y)|x)-1]$
-- statement:
--   This is the identity behind the comparative statics in the proof of Proposition 5 (Appendix, p. 35).
--
--   Fix a noise level $\varsigma > 0$ at which Assumption 3 holds, a cutoff $y$, and a signal $x$. Let $\hat\theta(y)$ be the critical state of the cutoff profile $\text{cutoff}(y)$, under which dissidents attack exactly at signals below $y$. The regime falls exactly in the states $\theta \le \hat\theta(y)$. Let $U(c,x,y)$ be the interim gain from attacking rather than abstaining at signal $x$ when the cost of a failed attack is $c$. Then for every $c$,
--   $$U(c,x,y) = (1+c)\,F_\theta\big(\hat\theta(y)\mid x\big) - c,$$
--   where $F_\theta(\cdot\mid x)$ is the posterior distribution function of the state given the signal $x$. Consequently, for all costs $c, c'$,
--   $$U(c',x,y) - U(c,x,y) = (c'-c)\,\big[F_\theta\big(\hat\theta(y)\mid x\big) - 1\big].$$
--
--   The second display is the equation in the paper. It shows that the gain is affine in the cost, with nonpositive slope. Raising the cost of failure therefore lowers the gain from attacking against every cutoff profile.
--
--   **Formalization Note** The critical-state map $\hat\theta$ is quantified universally through its defining property $\theta \le A(\text{cutoff }k)(\theta) \iff \theta \le \hat\theta(k)$, where $A$ is the attack mass. The event $\{\theta < A(\theta)\}$ in the definition of the gain differs from $\{\theta \le \hat\theta(y)\}$ by at most one point.
-- source:
--   Reputation in the Shadow of Exit (mission resource paper), Appendix, proof of Proposition 5, p. 35 ("U_i(c',x,y) - U_i(c,x,y) = (c' - c)[F_theta(theta*(y)|x) - 1] < 0")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem gain_cost_difference (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (y x : ℝ) (θh : ℝ → ℝ)
    (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) :
    (∀ c, G.gain ς c (RegimeGame.cutoff y).1 x = (1 + c) * G.condCdfTheta ς x (θh y) - c) ∧
      ∀ c c', G.gain ς c' (RegimeGame.cutoff y).1 x - G.gain ς c (RegimeGame.cutoff y).1 x =
        (c' - c) * (G.condCdfTheta ς x (θh y) - 1) := by sorry
