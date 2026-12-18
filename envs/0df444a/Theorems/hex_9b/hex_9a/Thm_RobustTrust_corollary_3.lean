-- Prove2me | Theorems.hex_9b.hex_9a.Thm_RobustTrust_corollary_3
-- name    : RobustTrust.corollary_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:14.370689+00:00
-- url     : https://prove2.me/theorems/9b9af53f-9477-55b9-a9b4-4f085d055ac8
-- title:
--   Corollary 3 — binary state: interval trust region with clamping
-- statement:
--   If $|\Omega|=2$, every optimal strategy is equivalent to a trust region strategy with $T=[\underline\mu,\bar\mu]\subseteq[0,1]$ whose response at message $m$ is Bayes-optimal at $\max(\underline\mu,\min(m,\bar\mu))$: at $m$ for $m\in[\underline\mu,\bar\mu]$, at $\underline\mu$ for $m<\underline\mu$, at $\bar\mu$ for $m>\bar\mu$.
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
--   - reading: Definition 1's clauses for m ∈ T and m ∉ T ('for all' read 'for almost all', fn. 6) → both clauses at every message m ∈ ∆(Ω); P : ∆(Ω) → T an arbitrary function; reason: the misaligned adviser may send any message, so no message is negligible; the proof of Theorem 1 constructs the clauses at every message; Definition 1 does not ask P to be measurable
--   - reading: 'equivalent': together with some corresponding adviser's adversarial strategies, the two strategies induce the same joint distribution over states, types, messages and actions → ∃ β adversarial against σ and β' adversarial against σ' with equal probabilities of {ω} × S for every ω and every measurable S ⊆ Θ × ∆(Ω) × A; reason: literal quantifier (each strategy with its own adversarial strategy); Ω is finite and discrete, so this is equality of the joint laws
--   - generalization: Section 4 standing assumptions (regular problem, U ∈ C²[0, 1] with U'' > 0, τ with a positive continuous density on [0, 1]) → only |Ω| = 2 (Ω = Fin 2) and the general model's assumptions; reason: the corollary follows from Theorem 1 alone; the Section 4 setting is a special case
--   - reading: σ̂(m) = σ̂₀(x), σ̂₀(x) 'a Bayes-optimal private strategy' at x → σ̂(m) is Bayes-optimal at the belief max(μ̲, min(m, μ̄)); reason: σ̂₀ denotes some Bayes-optimal strategy; the three cases written with a clamp
--   - encoding: binary beliefs μ ∈ [0, 1] → Ω = Fin 2, belief coordinate m.1 1, binBelief x = (1 − x, x); reason: same objects
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Corollary 3, p. 25 (PDF 26)

import Mathlib
import Definitions.hex_17.hex_45.Def_RobustTrust_Binary
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Corollary 3 (arXiv:2602.09490v3, Corollary 3, p. 25 (PDF 26)). If `|Ω| = 2`, any optimal
strategy `σ*` is equivalent to a trust region strategy with `T = [μ̲, μ̄]`: if `m ∈ [μ̲, μ̄]`,
`σ̂(m) = σ̂₀(m)`; if `m < μ̲`, `σ̂(m) = σ̂₀(μ̲)`; if `m > μ̄`, `σ̂(m) = σ̂₀(μ̄)`, where `σ̂₀(μ)` denotes a
Bayes-optimal private strategy at `μ`.

**Formalization Note.** "`σ̂(m) = σ̂₀(x)`" is read as "`σ̂(m)` is Bayes-optimal at `x`", and the
three cases are written as Bayes-optimality at `max(μ̲, min(m, μ̄))`. The remaining Section 4
assumptions (density, regularity, smoothness of `U`) are not needed and not assumed. -/
theorem corollary_3 (D : DecisionProblem (Fin 2)) (hD : D.IsAdmissible) (μ₀ : Belief (Fin 2))
    (τ : Measure (Belief (Fin 2))) (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    ∀ σ : AgentStrat D, IsOptimal D τ α σ →
      ∃ (σ' : AgentStrat D) (lo hi : ℝ), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 ∧ Equivalent D τ α σ σ' ∧
        (∃ P : Belief (Fin 2) → Belief (Fin 2), IsTRS D σ' (trustInterval lo hi) P) ∧
        ∀ m : Belief (Fin 2), IsBayesOptimal D (binBelief (max lo (min (m.1 1) hi))) (privAt D σ' m) := by sorry

end RobustTrust
