-- Prove2me | Theorems.hex_7f.hex_81.Thm_ReputationExit_assumption_3_gaussian_noise
-- name    : ReputationExit.assumption_3_gaussian_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:30:05.309021+00:00
-- url     : https://prove2.me/theorems/7f81b5ea-8fc3-5cef-915b-24a333e9fde1
-- title:
--   Assumption 3 with normal noise holds iff the prior is a differentiable, positive, symmetric density
-- statement:
--   With normal noise, Assumption 3 of the paper is automatic for every differentiable symmetric prior: the prior need not be normal (Luo, *Reputation in the Shadow of Exit*, Assumption 3, p. 20; footnote 21, p. 20).
--
--   **Setting.** In the regime-change game of Section 5, the state $\theta$ has prior density $p$, and each dissident observes $x=\theta+\varsigma e$, where $e$ has the standard normal density
--   $$
--   q(e)=\frac{1}{\sqrt{2\pi}}\,e^{-e^2/2}.
--   $$
--   Assumption 3 (Informational Regularity) at noise level $\varsigma$ requires:
--
--   1. strictly positive, bounded, continuous densities $q$ and $p$, with $q$ symmetric about $0$ and $p$ symmetric about a mean $\mu\in(0,1)$;
--   2. a strictly positive, differentiable first-order posterior density of $\theta$ given $x$, whose distribution function is decreasing in $x$;
--   3. a strictly positive, differentiable second-order density of another dissident's signal given $x$, whose distribution function is decreasing in $x$.
--
--   **Statement.** For every $\varsigma>0$, Assumption 3 holds at $\varsigma$ if and only if:
--
--   1. $p$ is differentiable;
--   2. $p(\theta)>0$ for all $\theta$;
--   3. $p$ is bounded, integrable, and $\int p=1$;
--   4. $p(\mu+x)=p(\mu-x)$ for all $x$;
--   5. $\mu\in(0,1)$.
--
--   Footnote 21 observes that Assumption 3 nests the normal-normal information structure. This result shows that, once the noise is normal, the prior can be any differentiable symmetric density. The reason is that the normal density is log-concave, so posteriors are ordered by the monotone likelihood ratio property for every prior. Both monotonicity requirements of Assumption 3 then hold automatically, and only differentiability and positivity of the prior remain. Differentiability of $p$ is also necessary.
--
--   **Formalization Note.** The game is `⟨cmax, hcmax, kappa, mu, p, q⟩` with $q$ written as `Real.exp (-(e ^ 2) / 2) / Real.sqrt (2 * Real.pi)`. The cost parameters $\bar c$ and $\kappa$ play no role.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Assumption 3 (Informational Regularity), p. 20; footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory

/-- Luo, arXiv:2404.18884v8, Assumption 3 (Informational Regularity), p. 20, and footnote 21 (it nests the normal-normal structure): with standard normal noise q(e) = exp(-e²/2)/√(2π), Assumption 3 holds at a noise level ς > 0 if and only if the prior p is a differentiable, strictly positive, bounded, integrable probability density, symmetric about mu ∈ (0,1). No Gaussian shape of the prior is needed. -/
theorem assumption_3_gaussian_noise (cmax : ℝ) (hcmax : 0 < cmax) (kappa p : ℝ → ℝ) (mu : ℝ) (ς : ℝ) (hς : 0 < ς) :
    (⟨cmax, hcmax, kappa, mu, p,
        fun e => Real.exp (-(e ^ 2) / 2) / Real.sqrt (2 * Real.pi)⟩ : RegimeGame).Assumption3 ς ↔
      (Differentiable ℝ p ∧ (∀ θ, 0 < p θ) ∧ BddAbove (Set.range p) ∧ Integrable p ∧
        ∫ θ, p θ = 1 ∧ (∀ x, p (mu + x) = p (mu - x)) ∧ mu ∈ Set.Ioo (0 : ℝ) 1) := by sorry

end ReputationExit
