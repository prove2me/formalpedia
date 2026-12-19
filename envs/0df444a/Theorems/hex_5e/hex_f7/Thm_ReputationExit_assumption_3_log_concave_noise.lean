-- Prove2me | Theorems.hex_5e.hex_f7.Thm_ReputationExit_assumption_3_log_concave_noise
-- name    : ReputationExit.assumption_3_log_concave_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:37:22.037498+00:00
-- url     : https://prove2.me/theorems/5ef75e87-acc1-56ea-9204-260864b33b2d
-- title:
--   Assumption 3 for log-concave $C^1$ noise holds iff the prior is a differentiable, positive, symmetric density
-- statement:
--   For log-concave noise, the belief-monotonicity requirements of Assumption 3 hold for every prior, so the assumption reduces to plain regularity of the prior (Luo, *Reputation in the Shadow of Exit*, Assumption 3, p. 20; footnote 21, p. 20).
--
--   **Setting.** In the regime-change game of Section 5, the state $\theta$ has prior density $p$ and each dissident observes $x=\theta+\varsigma e$, where $e$ has density $q$. Assumption 3 at noise level $\varsigma$ asks for:
--
--   1. strictly positive, bounded, continuous densities, with $q$ symmetric about $0$ and $p$ symmetric about $\mu\in(0,1)$;
--   2. a positive differentiable first-order posterior density whose distribution function is decreasing in the signal;
--   3. a positive differentiable second-order density whose distribution function is decreasing in the signal.
--
--   **Hypotheses on the noise.** Let $q,q':\mathbb R\to\mathbb R$ and constants $Q,Q'$ satisfy:
--
--   1. $q$ is continuous and $0<q(e)\le Q$ for all $e$;
--   2. $q$ is integrable, $\int q=1$, and $q(-e)=q(e)$;
--   3. $q$ has derivative $q'(e)$ at every $e$, where $q'$ is continuous and $|q'|\le Q'$;
--   4. (log-concavity) for all $u_1\le u_2$ and $d\ge0$,
--   $$
--   q(u_2+d)\,q(u_1)\le q(u_1+d)\,q(u_2).
--   $$
--
--   **Statement.** For every $\varsigma>0$, Assumption 3 holds at $\varsigma$ if and only if:
--
--   1. $p$ is differentiable;
--   2. $p(\theta)>0$ for all $\theta$;
--   3. $p$ is bounded, integrable, and $\int p=1$;
--   4. $p(\mu+x)=p(\mu-x)$ for all $x$;
--   5. $\mu\in(0,1)$.
--
--   Condition 4 on $q$ says that $q(u+d)/q(u)$ is nonincreasing in $u$, i.e. $\log q$ is concave. It makes the posterior of $\theta$ increase in the signal in the likelihood-ratio order for every prior, which yields both monotonicity requirements of Assumption 3. The normal and logistic densities are the leading examples, so footnote 21's normal-normal case is one instance among many.
--
--   **Formalization Note.** The game is `⟨cmax, hcmax, kappa, mu, p, q⟩`. The cost parameters $\bar c$ and $\kappa$ play no role.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Assumption 3 (Informational Regularity), p. 20; footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory

/-- Luo, arXiv:2404.18884v8, Assumption 3 (Informational Regularity), p. 20: if the noise density q is continuous, strictly positive, bounded, a symmetric probability density, C¹ with bounded continuous derivative, and log-concave in the likelihood-ratio form q(u₂+d) q(u₁) ≤ q(u₁+d) q(u₂) for u₁ ≤ u₂, d ≥ 0, then for every ς > 0 Assumption 3 holds iff the prior p is a differentiable, strictly positive, bounded, integrable probability density, symmetric about mu ∈ (0,1). -/
theorem assumption_3_log_concave_noise (q q' : ℝ → ℝ) (Q Q' : ℝ) (hqc : Continuous q) (hqpos : ∀ e, 0 < q e)
    (hqle : ∀ e, q e ≤ Q) (hqi : Integrable q) (hq1 : ∫ e, q e = 1) (hqs : ∀ e, q (-e) = q e)
    (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'c : Continuous q') (hq'le : ∀ e, |q' e| ≤ Q')
    (hmlr : ∀ u1 u2 d : ℝ, u1 ≤ u2 → 0 ≤ d → q (u2 + d) * q u1 ≤ q (u1 + d) * q u2)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa p : ℝ → ℝ) (mu : ℝ) (ς : ℝ) (hς : 0 < ς) :
    (⟨cmax, hcmax, kappa, mu, p, q⟩ : RegimeGame).Assumption3 ς ↔
      (Differentiable ℝ p ∧ (∀ θ, 0 < p θ) ∧ BddAbove (Set.range p) ∧ Integrable p ∧
        ∫ θ, p θ = 1 ∧ (∀ x, p (mu + x) = p (mu - x)) ∧ mu ∈ Set.Ioo (0 : ℝ) 1) := by sorry

end ReputationExit
