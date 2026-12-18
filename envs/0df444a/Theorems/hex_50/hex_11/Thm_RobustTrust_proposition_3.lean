-- Prove2me | Theorems.hex_50.hex_11.Thm_RobustTrust_proposition_3
-- name    : RobustTrust.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:10.84582+00:00
-- url     : https://prove2.me/theorems/5011fbe3-1866-50d7-a7ef-41a83f1302c7
-- title:
--   Proposition 3 (Change in Information Sensitivity) — less information-sensitive at high beliefs ⇒ higher trust region in the strong set order
-- statement:
--   Let two problems satisfy the Section 4 assumptions with the same adviser density and the same $\alpha\in[0,1]$, with $U_1$ less information-sensitive at higher beliefs than $U_2$. If $[\underline\mu_i,\bar\mu_i]$ is the optimal trust interval of problem $i$, then $\underline\mu_2\le\underline\mu_1$ and $\bar\mu_2\le\bar\mu_1$ ($T_1$ is higher than $T_2$ in the strong set order).
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
--   - reading: Definition 1's clauses for m ∈ T and m ∉ T ('for all' read 'for almost all', fn. 6) → both clauses at every message m ∈ ∆(Ω); P : ∆(Ω) → T an arbitrary function; reason: the misaligned adviser may send any message, so no message is negligible; the proof of Theorem 1 constructs the clauses at every message; Definition 1 does not ask P to be measurable
--   - reading: 'equivalent': together with some corresponding adviser's adversarial strategies, the two strategies induce the same joint distribution over states, types, messages and actions → ∃ β adversarial against σ and β' adversarial against σ' with equal probabilities of {ω} × S for every ω and every measurable S ⊆ Θ × ∆(Ω) × A; reason: literal quantifier (each strategy with its own adversarial strategy); Ω is finite and discrete, so this is equality of the joint laws
--   - encoding: binary beliefs μ ∈ [0, 1] (probability of ω = 1); τ a density on M = [0, 1]; U ∈ C²[0, 1] → Ω = Fin 2 with beliefs binBelief x = (1 − x, x); τ = binTau dens, the image of dens·Lebesgue on [0, 1]; U(x) = indirectU D (binBelief x); U'' = secondDeriv U, derivatives within [0, 1]; reason: same objects; one-sided derivatives at the endpoints of [0, 1]
--   - reading: Definition 4 / Lemma 8: U₁''(μ)/U₂''(μ) 'is decreasing' → U₁''(y) U₂''(x) ≤ U₁''(x) U₂''(y) for 0 ≤ x ≤ y ≤ 1 (IsLessInfoSensitive); reason: weakly decreasing, in the cross-multiplied likelihood-ratio form that the proof of Lemma 8 uses; identical to a decreasing ratio where U₂'' > 0 and meaningful where U₂'' vanishes
--   - reading: 'the trust region T_i corresponding to U_i' → any [μ̲_i, μ̄_i] with IsOptimalTrustInterval for problem i; reason: the trust region of Proposition 1 for each problem
--   - encoding: strong set order on intervals → μ̲₂ ≤ μ̲₁ ∧ μ̄₂ ≤ μ̄₁; reason: for intervals the strong set order compares both endpoints
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Proposition 3, p. 28 (PDF 29); proof Appendix A.8

import Mathlib
import Definitions.hex_17.hex_45.Def_RobustTrust_Binary
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Proposition 3 (Change in Information Sensitivity) (arXiv:2602.09490v3, Proposition 3,
p. 28 (PDF 29); proof Appendix A.8). Suppose that `U₁(μ)` is less information-sensitive at
higher beliefs than `U₂(μ)` (Definition 4). Then the trust region `T₁ = [μ̲₁, μ̄₁]` corresponding
to `U₁` is higher in the strong set order than the trust region `T₂ = [μ̲₂, μ̄₂]` corresponding to
`U₂`: `μ̲₂ ≤ μ̲₁` and `μ̄₂ ≤ μ̄₁`.

**Formalization Note.** Both problems satisfy the Section 4 assumptions with the same adviser
density `τ` (hence the same prior) and the same `α ∈ [0, 1]`; `T_i` is the optimal trust region
of problem `i` (`IsOptimalTrustInterval`). The strong set order on intervals compares both
endpoints. -/
theorem proposition_3 (D₁ D₂ : DecisionProblem (Fin 2)) (τ : Measure (Belief (Fin 2)))
    (dens : ℝ → ℝ) (hS₁ : IsBinarySetting D₁ τ dens) (hS₂ : IsBinarySetting D₂ τ dens)
    (hsens : IsLessInfoSensitive (secondDeriv (binU D₁)) (secondDeriv (binU D₂)))
    (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (lo₁ hi₁ lo₂ hi₂ : ℝ)
    (hT₁ : IsOptimalTrustInterval D₁ τ α lo₁ hi₁) (hT₂ : IsOptimalTrustInterval D₂ τ α lo₂ hi₂) :
    lo₂ ≤ lo₁ ∧ hi₂ ≤ hi₁ := by sorry

end RobustTrust
