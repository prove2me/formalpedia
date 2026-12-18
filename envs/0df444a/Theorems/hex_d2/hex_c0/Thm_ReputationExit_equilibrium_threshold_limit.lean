-- Prove2me | Theorems.hex_d2.hex_c0.Thm_ReputationExit_equilibrium_threshold_limit
-- name    : ReputationExit.equilibrium_threshold_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:19:59.667907+00:00
-- url     : https://prove2.me/theorems/d2c05089-8aa9-52a0-8fb6-00de018eb81a
-- title:
--   Equilibrium cutoffs and critical states converge to $1/(1+c)$
-- statement:
--   This is the opening step of the proof of Theorem 2 (Appendix, p. 36): as the signals become precise, every equilibrium cutoff, and the critical state it induces, converges to the risk-dominant threshold
--   $$\theta_c = \frac{1}{1+c}.$$
--
--   Consider the regime-change game with prior density $p$, noise density $q$ and noise level $\varsigma$. Assume that $p$ and $q$ are continuous, strictly positive, bounded and integrable, with $\int q = 1$. Fix a cost $c > 0$ and a tolerance $\eta > 0$. Write $\Phi_\varsigma(c,x)$ for the interim gain from attacking at signal $x$ when every dissident attacks exactly at signals below $x$. Write $\hat\theta_\varsigma(x)$ for the critical state of that cutoff profile: the regime falls exactly in states $\theta \le \hat\theta_\varsigma(x)$.
--
--   Then there is $\varsigma_0 > 0$ with the following property. For every $\varsigma \in (0,\varsigma_0)$ at which Assumption 3 holds, every equilibrium cutoff $x$, i.e. every $x$ with $\Phi_\varsigma(c,x) = 0$, satisfies
--   $$|x - \theta_c| < \eta \qquad\text{and}\qquad |\hat\theta_\varsigma(x) - \theta_c| < \eta.$$
--
--   This is the formal content of the sentence “$\theta^*(c) = \frac{1}{1+c}$” in the limit $\varsigma \to 0$. It is what identifies survival under the commitment posture $c$ with the prior probability $P_\theta\big(\theta > \tfrac{1}{1+c}\big)$.
--
--   **Formalization Note** The critical-state map is quantified universally through its defining property $\theta \le A_\varsigma(\text{cutoff }x)(\theta) \iff \theta \le \hat\theta_\varsigma(x)$, where $A_\varsigma$ is the attack mass.
-- source:
--   Reputation in the Shadow of Exit (mission resource paper), Appendix, proof of Theorem 2, p. 36 ("Since theta*(c) is continuous and zeros F_x(1/(1+c*)|theta) - theta, this implies theta*(c) = 1/(1+c)")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem equilibrium_threshold_limit (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {c : ℝ} (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς →
      ∀ x, G.gain ς c (RegimeGame.cutoff x).1 x = 0 →
        |x - 1 / (1 + c)| < η ∧ ∀ θh : ℝ → ℝ,
          (∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) →
          |θh x - 1 / (1 + c)| < η := by sorry
