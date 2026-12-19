-- Prove2me | Theorems.hex_49.hex_23.Thm_ReputationExit_assumption_3_logistic_noise
-- name    : ReputationExit.assumption_3_logistic_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:48:14.438162+00:00
-- url     : https://prove2.me/theorems/49235805-d3a2-5286-928f-0421f7411112
-- title:
--   With logistic noise, Assumption 3 holds iff the prior is a differentiable, positive, bounded symmetric density
-- statement:
--   With logistic noise, Assumption 3 of the regime-change game is a condition on the prior alone. It holds exactly when the prior density is a differentiable, positive, bounded probability density symmetric about its mean (Luo, *Reputation in the Shadow of Exit*, Assumption 3, p. 20, and footnote 21).
--
--   **Setting.** This is the regime-change game of Section 5: the regime's strength $\theta$ has prior density $p$ with mean parameter $\mu$, and each dissident observes $x=\theta+\varsigma\epsilon$ with noise density
--   $$
--   q(e)=\frac{1}{4\cosh^2(e/2)},
--   $$
--   the standard logistic density. The cost bound $\bar c>0$ and the cost function $\kappa$ are arbitrary. Assumption 3 at noise level $\varsigma$ requires:
--
--   1. continuous, positive, bounded, integrable densities $p$ and $q$ with total mass one, $q$ symmetric about $0$, $p$ symmetric about $\mu\in(0,1)$;
--   2. a strictly positive, differentiable posterior density of $\theta$ given $x$, whose CDF is decreasing in $x$;
--   3. a strictly positive, differentiable second-order density of another dissident's signal given $x$, whose CDF is decreasing in $x$.
--
--   **Statement.** For every $\varsigma>0$, Assumption 3 holds at $\varsigma$ if and only if
--
--   1. $p$ is differentiable,
--   2. $p(\theta)>0$ for every $\theta$,
--   3. $p$ is bounded above,
--   4. $p$ is integrable with $\int p=1$,
--   5. $p(\mu+x)=p(\mu-x)$ for every $x$,
--   6. $\mu\in(0,1)$.
--
--   The monotonicity requirements in parts (2) and (3) of Assumption 3 come for free: the logistic density is log-concave, so posteriors are ordered by the monotone likelihood ratio property for every prior. The only regularity Assumption 3 imposes on the prior is differentiability. In particular it imposes no bound on $p'$ or on $(\log p)'$, which is relevant for the uniqueness claims of Proposition 5 and Theorem 2.
--
--   **Formalization Note.** The game is written as the structure `⟨cmax, hcmax, kappa, mu, p, q⟩` with $q$ given explicitly.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Assumption 3 (Informational Regularity), p. 20, and footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set

/-- Luo, arXiv:2404.18884v8, Assumption 3 (Informational Regularity), p. 20, and footnote 21: with logistic noise q(e) = 1/(4 cosh²(e/2)), Assumption 3 holds at a noise level ς > 0 if and only if the prior density p is differentiable, strictly positive, bounded, integrable with total mass 1, and symmetric about a mean μ ∈ (0,1). -/
theorem assumption_3_logistic_noise (cmax : ℝ) (hcmax : 0 < cmax) (kappa p : ℝ → ℝ) (mu : ℝ) (ς : ℝ) (hς : 0 < ς) :
    (⟨cmax, hcmax, kappa, mu, p, fun e => 1 / (4 * Real.cosh (e / 2) ^ 2)⟩ : RegimeGame).Assumption3 ς ↔
      (Differentiable ℝ p ∧ (∀ θ, 0 < p θ) ∧ BddAbove (Set.range p) ∧ Integrable p ∧
        ∫ θ, p θ = 1 ∧ (∀ x, p (mu + x) = p (mu - x)) ∧ mu ∈ Set.Ioo (0 : ℝ) 1) := by sorry

end ReputationExit
