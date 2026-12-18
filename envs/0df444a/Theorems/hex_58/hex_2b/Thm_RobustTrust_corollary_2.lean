-- Prove2me | Theorems.hex_58.hex_2b.Thm_RobustTrust_corollary_2
-- name    : RobustTrust.corollary_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:25.2063+00:00
-- url     : https://prove2.me/theorems/582b4114-b958-5222-a5c9-6f1006fb546e
-- title:
--   Corollary 2 — the projection minimizes the regret d_σ over the trust region
-- statement:
--   Every optimal strategy is equivalent to a TRS $\sigma$ with trust region $T$ and projection $P$ such that $d_\sigma(m,P(m))\le d_\sigma(m,\mu)$ for every $m\notin T$ and every $\mu\in T$.
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
--   - reading: Definition 1's clauses for m ∈ T and m ∉ T ('for all' read 'for almost all', fn. 6) → both clauses at every message m ∈ ∆(Ω); P : ∆(Ω) → T an arbitrary function; reason: the misaligned adviser may send any message, so no message is negligible; the proof of Theorem 1 constructs the clauses at every message; Definition 1 does not ask P to be measurable
--   - reading: 'equivalent': together with some corresponding adviser's adversarial strategies, the two strategies induce the same joint distribution over states, types, messages and actions → ∃ β adversarial against σ and β' adversarial against σ' with equal probabilities of {ω} × S for every ω and every measurable S ⊆ Θ × ∆(Ω) × A; reason: literal quantifier (each strategy with its own adversarial strategy); Ω is finite and discrete, so this is equality of the joint laws
--   - encoding: sup over BR(μ) ∩ Im(σ) in d_σ (4) → real sSup of U(σ̂, m) over private strategies used by σ and Bayes-optimal at μ; reason: for μ ∈ T the set contains σ̂(μ) and is bounded by U(m), so this is the true supremum
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Corollary 2, p. 16 (PDF 17); proof p. 52 (PDF 53)

import Mathlib
import Definitions.hex_da.hex_6e.Def_RobustTrust_TrustRegion
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Corollary 2 (arXiv:2602.09490v3, Corollary 2, p. 16 (PDF 17); proof p. 52). Every optimal
strategy is equivalent to a TRS `σ` with a projection `P` satisfying, for every `m ∉ T`,
`P(m) ∈ argmin_{μ ∈ T} d_σ(m, μ)`, with the regret `d_σ` of (4). -/
theorem corollary_2 {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible) (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    ∀ σ : AgentStrat D, IsOptimal D τ α σ →
      ∃ (σ' : AgentStrat D) (T : Set (Belief Ω)) (P : Belief Ω → Belief Ω),
        IsTRS D σ' T P ∧ Equivalent D τ α σ σ' ∧
          ∀ m ∉ T, ∀ μ ∈ T, regret D σ' m (P m) ≤ regret D σ' m μ := by sorry

end RobustTrust
