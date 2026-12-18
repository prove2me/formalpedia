-- Prove2me | Theorems.hex_76.hex_52.Thm_RobustTrust_mva_positive_value
-- name    : RobustTrust.mva_positive_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:16:18.216047+00:00
-- url     : https://prove2.me/theorems/7652bbd7-b0f2-5e92-8a74-e981fe464cc5
-- title:
--   Advice has positive value above the minimal viable alignment in regular problems
-- statement:
--   Let $\mu_0$ be a full-support prior on the finite state space $\Omega$, let $\tau$ be a Bayes-plausible distribution of the adviser's posteriors with barycenter $\mu_0$, and let $\alpha\in[0,1]$ satisfy
--   $$\mathrm{MVA}(\tau)<\alpha.$$
--   Then in every admissible **regular** decision problem $D$ the agent strictly benefits from the adviser:
--   $$\Delta V\;=\;V^*(\alpha)-U(\mu_0)\;>\;0.$$
--
--   This is the "if" half of clause (2) of Theorem 3. Above the minimal viable alignment, no misaligned reporting strategy can make the overall message uninformative. In a regular problem any genuinely informative message structure is strictly valuable, because the prior-optimal decision rule cannot be optimal at a different posterior.
-- source:
--   Dworczak & Smolin, Robust Trust, arXiv:2602.09490v3, Theorem 3 (2), p. 23 (PDF 24); proof in Appendix A.4, p. 60 (PDF 61), last paragraph

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

theorem mva_positive_value {Ω : Type} [Fintype Ω] (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (hlt : mva τ μ₀ < α)
    (D : DecisionProblem Ω) (hD : D.IsAdmissible) (hreg : IsRegular D) :
    0 < valueOfAdvice D τ μ₀ α := by sorry

end RobustTrust
