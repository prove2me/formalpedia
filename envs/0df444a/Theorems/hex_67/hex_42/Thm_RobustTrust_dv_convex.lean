-- Prove2me | Theorems.hex_67.hex_42.Thm_RobustTrust_dv_convex
-- name    : RobustTrust.dv_convex
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:10.913346+00:00
-- url     : https://prove2.me/theorems/674284d7-e94c-56f4-968c-d2ecd28abddc
-- title:
--   Section 3.5 — ΔV is convex in α and strictly increasing where positive
-- statement:
--   For a fixed admissible problem and adviser information, $\alpha\mapsto\Delta V(\alpha)=V^*(\alpha)-V_0$ is convex on $[0,1]$, and if $0\le\alpha_1<\alpha_2\le1$ with $\Delta V(\alpha_1)>0$ then $\Delta V(\alpha_1)<\Delta V(\alpha_2)$.
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
--   - encoding: V₀ = sup_σ E_σ[u] in the absence of the adviser → V₀ = U(μ₀) (noAdviceValue); reason: without an adviser a strategy is a private strategy used at the prior belief
--   - reading: 'strictly increasing whenever positive' → α₁ < α₂ in [0, 1] and ΔV(α₁) > 0 imply ΔV(α₁) < ΔV(α₂); reason: the monotonicity statement of the sentence
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Section 3.5, p. 24 (PDF 25)

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Convexity of the value of advice (arXiv:2602.09490v3, Section 3.5, p. 24 (PDF 25)): `ΔV` is
convex in `α` and therefore strictly increasing whenever positive. -/
theorem dv_convex {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible)
    (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) (hτ : IsAdviserInfo μ₀ τ) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun α => valueOfAdvice D τ μ₀ α) ∧
      ∀ α₁ ∈ Icc (0 : ℝ) 1, ∀ α₂ ∈ Icc (0 : ℝ) 1, α₁ < α₂ → 0 < valueOfAdvice D τ μ₀ α₁ →
        valueOfAdvice D τ μ₀ α₁ < valueOfAdvice D τ μ₀ α₂ := by sorry

end RobustTrust
