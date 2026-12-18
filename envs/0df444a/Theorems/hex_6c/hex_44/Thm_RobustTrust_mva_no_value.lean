-- Prove2me | Theorems.hex_6c.hex_44.Thm_RobustTrust_mva_no_value
-- name    : RobustTrust.mva_no_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:16:18.162913+00:00
-- url     : https://prove2.me/theorems/6c444fb7-e8bd-589b-9d43-b8f8a7d0433d
-- title:
--   Advice is worthless at or below the minimal viable alignment
-- statement:
--   Let $\mu_0$ be a full-support prior on the finite state space $\Omega$ and let $\tau\in\Delta(\Delta(\Omega))$ be the adviser's information, a Bayes-plausible distribution of posteriors with barycenter $\mu_0$. Let $\alpha\in[0,1]$ be the probability that the adviser is aligned, and suppose that
--   $$\alpha\le \mathrm{MVA}(\tau).$$
--   Then for every admissible decision problem $D$ the value of advice is nonpositive:
--   $$\Delta V \;=\; V^*(\alpha)-V_0\;\le\;0,$$
--   where $V^*$ is the agent's optimal guaranteed payoff with the adviser and $V_0=U(\mu_0)$ is the optimal payoff without the adviser.
--
--   This is the "only if" half of clauses (1) and (2) of Theorem 3: if the misaligned adviser can make the overall message uninformative, the agent cannot gain from listening. At $\alpha=\mathrm{MVA}(\tau)$ the statement covers the boundary case, where the supremum defining the MVA need not be attained a priori.
-- source:
--   Dworczak & Smolin, Robust Trust, arXiv:2602.09490v3, Theorem 3 (1)-(2), p. 23 (PDF 24); proof in Appendix A.4, p. 59-60 (PDF 60-61), last paragraph ('if the misaligned adviser can make the overall message uninformative, advice has no value in any decision problem')

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

theorem mva_no_value {Ω : Type} [Fintype Ω] (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (hle : α ≤ mva τ μ₀)
    (D : DecisionProblem Ω) (hD : D.IsAdmissible) : valueOfAdvice D τ μ₀ α ≤ 0 := by sorry

end RobustTrust
