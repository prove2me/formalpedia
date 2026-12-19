-- Prove2me | Theorems.hex_88.hex_30.Thm_ReputationExit_survival_monotone
-- name    : ReputationExit.survival_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:27:08.409503+00:00
-- url     : https://prove2.me/theorems/8830e564-78b4-58eb-9caf-277dd9109e5d
-- title:
--   Survival probability is decreasing in the attack
-- statement:
--   This is the survival part of the monotonicity of the regime-change game (Definition 3) when attacks are ordered in the standard way.
--
--   Let $p$ be a strictly positive integrable prior density, $q$ a strictly positive integrable noise density, and $\varsigma \in \mathbb R$ a noise level.
--
--   1. **Scalar aggregate.** The survival probability as a function of the aggregate attack $A$,
--   $$f(A) = P_\theta(A \le \theta) = \int_{A}^{\infty} p(\theta)\, d\theta ,$$
--   is strictly decreasing: if $A < A'$ then $f(A') < f(A)$.
--   2. **Attack profiles.** Let $\pi, \pi'$ be attack profiles with $\pi(x) \le \pi'(x)$ for every signal $x$. Then the aggregate attack is larger under $\pi'$ at every state,
--   $$A_\pi(\theta) = \int \pi(\theta + \varsigma e)\, q(e)\, de \;\le\; A_{\pi'}(\theta),$$
--   and the regime survives less often: $P_\theta(A_{\pi'} \le \theta) \le P_\theta(A_\pi \le \theta)$.
--
--   Together with the flow payoff $v = 1 - \kappa(c)$ (constant in the attack), this gives the monotonicity conditions on $f$ and $v$ that the paper uses to apply Theorem 1 and its converse to the global game.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Section 5.1, p. 21: "Finally, the game is clearly monotone when A is ordered in the standard way in R"; Definition 3 (monotone primitives), p. 14

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem survival_monotone (G : RegimeGame) (hqpos : ∀ x, 0 < G.q x)
    (hqi : Integrable G.q) (hppos : ∀ x, 0 < G.p x) (hpi : Integrable G.p) (ς : ℝ) :
    (∀ A A' : ℝ, A < A' → ∫ θ in Ici A', G.p θ < ∫ θ in Ici A, G.p θ) ∧
    ∀ π π' : AttackProfile, (∀ x, π.1 x ≤ π'.1 x) →
      (∀ θ, G.attackMass ς π.1 θ ≤ G.attackMass ς π'.1 θ) ∧
      G.survivalProb ς π'.1 ≤ G.survivalProb ς π.1 := by sorry
