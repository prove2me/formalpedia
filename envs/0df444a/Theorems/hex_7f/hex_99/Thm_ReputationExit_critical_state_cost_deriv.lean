-- Prove2me | Theorems.hex_7f.hex_99.Thm_ReputationExit_critical_state_cost_deriv
-- name    : ReputationExit.critical_state_cost_deriv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:54:43.426086+00:00
-- url     : https://prove2.me/theorems/7f999aeb-2b50-570a-bdd0-456cae37946d
-- title:
--   Cost derivative of the critical state $\partial\theta^*/\partial c$
-- statement:
--   This is the implicit-function computation in the proof of Proposition 5: the critical state below which the regime falls moves in the same direction as the equilibrium cutoff, and its derivative in the cost has an explicit formula.
--
--   Fix $\varsigma > 0$ and a continuous, strictly positive, integrable noise density $q$ with $\int q = 1$. For a cutoff $k$, let $\hat\theta(k)$ be the critical state of the cutoff profile $s = \mathbf 1\{x < k\}$: the regime falls exactly at the states $\theta \le \hat\theta(k)$ with $\theta \le A_s(\theta)$. Write $F_x(x\mid\theta) = \int_{-\infty}^{(x-\theta)/\varsigma} q$ for the signal CDF. Then
--   $$f_x(x\mid\theta) = \frac{q\big((x-\theta)/\varsigma\big)}{\varsigma}, \qquad \partial_2 F_x(x\mid\theta) = -\frac{q\big((x-\theta)/\varsigma\big)}{\varsigma}.$$
--   Let $c \mapsto x^*(c)$ be a cutoff schedule that is differentiable at $c$ with derivative $\partial x^*/\partial c = d$, and let $\theta^*(c) = \hat\theta(x^*(c))$. Then $\theta^*$ is differentiable at $c$ with
--   $$\frac{\partial \theta^*(c)}{\partial c} = -\Big(f_x(x^*(c)\mid\theta^*)\,\frac{\partial x^*(c)}{\partial c}\Big)\Big(\partial_2 F_x(x^*(c)\mid\theta^*) - 1\Big)^{-1},$$
--   evaluated at $\theta^* = \theta^*(c)$. If moreover $x^*$ is decreasing at $c$ ($d < 0$), then $\partial\theta^*/\partial c < 0$.
--
--   So if a higher cost of failed attacks lowers the attack cutoff, it also lowers the critical state: the set of states where attacks succeed shrinks.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Appendix, proof of Proposition 5, p. 35: "Applying the implicit function theorem again implies its derivative is given by ∂θ*(c)/∂c = −(f_x(x*(c)|θ) ∂x*(c)/∂c)(∂2F_x(x*(c)|θ) − 1)^{-1}, which is negative so long as x*(c) is decreasing"

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem critical_state_cost_deriv (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hqc : Continuous G.q) (hqpos : ∀ x, 0 < G.q x) (hqi : Integrable G.q)
    (hq1 : ∫ x, G.q x = 1) (θh : ℝ → ℝ)
    (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k)
    (xs : ℝ → ℝ) (c d : ℝ) (hxs : HasDerivAt xs d c) :
    HasDerivAt (fun c' => θh (xs c'))
      (-((G.q ((xs c - θh (xs c)) / ς) / ς) * d) /
        (-(G.q ((xs c - θh (xs c)) / ς) / ς) - 1)) c ∧
    (d < 0 → -((G.q ((xs c - θh (xs c)) / ς) / ς) * d) /
        (-(G.q ((xs c - θh (xs c)) / ς) / ς) - 1) < 0) := by sorry
