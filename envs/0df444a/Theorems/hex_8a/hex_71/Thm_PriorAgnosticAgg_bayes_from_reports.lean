-- Prove2me | Theorems.hex_8a.hex_71.Thm_PriorAgnosticAgg_bayes_from_reports
-- name    : PriorAgnosticAgg.bayes_from_reports
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:08:19.14756+00:00
-- url     : https://prove2.me/theorems/8a718a9d-5875-5230-9959-8332785854c2
-- title:
--   Known-state Bayesian forecast in terms of the reports
-- statement:
--   Take the state space $\{0,1\}$ with prior $\mu=\Pr[\theta=1]\in(0,1)$. Two experts receive conditionally independent binary signals with $u_i=\Pr[s_i=1\mid\theta=0]$ and $v_i=\Pr[s_i=1\mid\theta=1]$ in $[0,1]$. For a signal profile $(s_1,s_2)$ in which both signals have positive probability, the experts report
--   $$x_i=\Pr[\theta=1\mid s_i].$$
--   The omniscient Bayesian forecast is then
--   $$f^{\mathrm{Bayes}}(x_1,x_2)=\Pr[\theta=1\mid s_1,s_2]=\frac{x_1x_2(1-\mu)}{x_1x_2(1-\mu)+(1-x_1)(1-x_2)\mu}.$$
--
--   This is the formula for the omniscient aggregator in the known-state benchmark (Section 3.3). It shows that, once $\mu$ is known, the Bayesian forecast depends on the signals only through the reports.
--
--   **Formalization Note** The posteriors are the platform's weighted averages `wavg` with states $0$ and $1$.
-- source:
--   arXiv:2604.24517v2, Section 3.3, p. 15 (formula for f^Bayes(x1,x2) in the known-state benchmark)

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem bayes_from_reports (lam u₁ v₁ u₂ v₂ : ℝ) (s₁ s₂ : Bool) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1)
    (hm₁ : 0 < (1 - lam) * lik u₁ s₁ + lam * lik v₁ s₁) (hm₂ : 0 < (1 - lam) * lik u₂ s₂ + lam * lik v₂ s₂) :
    wavg ((1 - lam) * lik u₁ s₁ * lik u₂ s₂) (lam * lik v₁ s₁ * lik v₂ s₂) 0 1 =
      wavg ((1 - lam) * lik u₁ s₁) (lam * lik v₁ s₁) 0 1 * wavg ((1 - lam) * lik u₂ s₂) (lam * lik v₂ s₂) 0 1 *
          (1 - lam) /
        (wavg ((1 - lam) * lik u₁ s₁) (lam * lik v₁ s₁) 0 1 * wavg ((1 - lam) * lik u₂ s₂) (lam * lik v₂ s₂) 0 1 *
            (1 - lam) +
          (1 - wavg ((1 - lam) * lik u₁ s₁) (lam * lik v₁ s₁) 0 1) *
            (1 - wavg ((1 - lam) * lik u₂ s₂) (lam * lik v₂ s₂) 0 1) * lam) := by sorry
end PriorAgnosticAgg
