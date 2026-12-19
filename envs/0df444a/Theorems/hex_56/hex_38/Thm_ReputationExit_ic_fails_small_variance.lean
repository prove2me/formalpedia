-- Prove2me | Theorems.hex_56.hex_38.Thm_ReputationExit_ic_fails_small_variance
-- name    : ReputationExit.ic_fails_small_variance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:35:53.199211+00:00
-- url     : https://prove2.me/theorems/56380041-2361-5a15-b643-6445a5e448c9
-- title:
--   Incentive constraint fails for small prior variance when $1/(1+c^*)>\mu$
-- statement:
--   This is the step of the proof of Theorem 2 that handles the converse direction: when the critical state for the commitment posture exceeds the prior mean, so that $\tfrac{1}{1+c^*} > \mu$, the long-run player's incentive constraint fails once the prior variance is small.
--
--   Fix a noise level $\varsigma > 0$ at which Assumption 3 holds, and a set $C$ of long-run actions containing $0$. Let $\pi_0$ be a Nash profile of the dissidents against the pure action $0$. Let $\pi$ be any attack profile under which the regime falls at every state $\theta \le \mu + \eta$, that is, $\theta < A_\pi(\theta)$ whenever $\theta \le \mu + \eta$, where $\eta > 0$. Assume $\operatorname{var}(\theta)$ is finite, and write $f = P_\theta(\pi)$ and $f_0 = P_\theta(\pi_0)$. If
--   $$\frac{\operatorname{var}(\theta)}{\eta^2} \le 1 \qquad\text{and}\qquad \frac{\operatorname{var}(\theta)}{\eta^2} < \kappa,$$
--   then
--   $$\frac{f - f_0}{1 - f_0} < \kappa .$$
--
--   Here $1 - f_0 > 0$ because, at zero cost, the regime survives only on $[1,\infty)$, which carries prior mass strictly less than $1$. In the converse direction of Theorem 2, $\pi$ is the equilibrium against $c^*$, whose critical state lies above $\mu + \eta$, and $\kappa = \kappa(c^*)$. Since $\tfrac{f - f_0}{1 - f_0} \ge \kappa$ is necessary for $c^*$ to be incentive compatible, $c^*$ cannot be sustained once $\tau$ is small.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Appendix, proof of Theorem 2, pp. 36-37: "Note a necessary condition for incentive constraints to hold is (Pθ(c*)−Pθ(0))/(1−Pθ(0)) > κ(c*) ... ≤ (τ/η²−Pθ(0))/(1−Pθ(0)). Hence this term is bounded from above by κ(c*) for all sufficiently small τ"

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem ic_fails_small_variance (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hA3 : G.Assumption3 ς) {C : Set ℝ} (h0 : (0 : ℝ) ∈ C) (π0 : AttackProfile)
    (hπ0 : π0 ∈ G.nash ς (PMF.pure ⟨0, h0⟩)) (π : AttackProfile)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) {η : ℝ} (hη : 0 < η)
    (hπ : ∀ θ, θ ≤ G.mu + η → θ < G.attackMass ς π.1 θ) {k : ℝ}
    (hε1 : G.variance / η ^ 2 ≤ 1) (hεk : G.variance / η ^ 2 < k) :
    (G.survivalProb ς π.1 - G.survivalProb ς π0.1) / (1 - G.survivalProb ς π0.1) < k := by sorry
