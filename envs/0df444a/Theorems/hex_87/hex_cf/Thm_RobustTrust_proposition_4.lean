-- Prove2me | Theorems.hex_87.hex_cf.Thm_RobustTrust_proposition_4
-- name    : RobustTrust.proposition_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:40:24.69914+00:00
-- url     : https://prove2.me/theorems/87cfd45d-4956-54a5-82dd-fbe7cbb1d5ec
-- title:
--   Proposition 4 (Binary Action Solution) — full trust if α > α̂, no trust if α < α̂, both at α = α̂
-- statement:
--   Binary action $A=\{a_1,a_2\}$, a single type, $u(a_1,\cdot)\equiv0$, $v(\mu)=E_\mu[u(a_2,\omega)]$, Assumption 2, $\alpha\in[0,1]$. If $\alpha\ne\hat\alpha$ an optimal strategy exists; if $\alpha>\hat\alpha$ every optimal strategy is equivalent to a robustly rationalizable TRS with $T=\Delta(\Omega)$; if $\alpha<\hat\alpha$ every optimal strategy is equivalent to a robustly rationalizable TRS with $T=\{\mu_0\}$; if $\alpha=\hat\alpha$ both full trust and no trust are realized by optimal, robustly rationalizable TRSs.
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
--   - reading: Definition 1's clauses for m ∈ T and m ∉ T ('for all' read 'for almost all', fn. 6) → both clauses at every message m ∈ ∆(Ω); P : ∆(Ω) → T an arbitrary function; reason: the misaligned adviser may send any message, so no message is negligible; the proof of Theorem 1 constructs the clauses at every message; Definition 1 does not ask P to be measurable
--   - reading: 'equivalent': together with some corresponding adviser's adversarial strategies, the two strategies induce the same joint distribution over states, types, messages and actions → ∃ β adversarial against σ and β' adversarial against σ' with equal probabilities of {ω} × S for every ω and every measurable S ⊆ Θ × ∆(Ω) × A; reason: literal quantifier (each strategy with its own adversarial strategy); Ω is finite and discrete, so this is equality of the joint laws
--   - reading: Definition 2: σ̂*(m) Bayes-optimal at the interim belief P_β*(·|m) for all m ∈ M → some measurable version p of the posterior (∫_A p(m)(ω) q(dm) = ν_ω(A) for every measurable A, q the message law) with σ̂*(m) Bayes-optimal at p(m) for every m ∈ M; β* adversarial among all reporting strategies and β*(M | s) = 1 for s ∈ M; reason: P_β*(·|m) is a Radon–Nikodym derivative defined only q-almost surely (Appendix A.3, p. 52); the proof of Theorem 2 constructs such a version
--   - reading: 'it is unique' → every optimal strategy is equivalent to a robustly rationalizable TRS with the stated trust region; reason: strategies that differ only at messages or types of probability zero induce the same outcomes, so the kernel itself is never unique; read up to the paper's equivalence
--   - encoding: L(τ̂), G(τ̂) as integrals against τ̂, the law of v under τ (27) → ∫ max(0, −v) dτ and ∫ max(0, v) dτ; reason: change of variables
--   - encoding: A = {a₁, a₂}, |Θ| = 1, u(a₁, ·) ≡ 0 → a₁ ≠ a₂ exhaust D.A; Unique D.Θ; u(a₁, ω, θ) = 0; reason: same setting
--   - reading: 'both full trust and no trust are optimal and robustly rationalizable' → some optimal robustly rationalizable strategy is a TRS with T = ∆(Ω), and some with T = {μ₀}; reason: the two trust regions of the proof
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Proposition 4, p. 70 (PDF 71); proof pp. 71–73

import Mathlib
import Definitions.hex_c0.hex_49.Def_RobustTrust_Extensions
import Definitions.hex_1d.hex_08.Def_RobustTrust_Rationalizable
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Proposition 4 (Binary Action Solution) (arXiv:2602.09490v3, Proposition 4, p. 70 (PDF 71)).
Binary action `A = {a₁, a₂}`, a single type, `u(a₁, ·) ≡ 0`, `v(μ) = E_μ[u(a₂, ω)]`, and
Assumption 2. If `α ≠ α̂(τ̂)`, the optimal solution exists, is unique, and is robustly
rationalizable, with trust region `T = ∆(Ω)` (all messages trusted) if `α > α̂(τ̂)` and
`T = {μ₀}` (no message trusted) if `α < α̂(τ̂)`. If `α = α̂(τ̂)`, both full trust and no trust are
optimal and robustly rationalizable.

**Formalization Note.** "Unique" is read up to the paper's equivalence: every optimal strategy is
equivalent to a robustly rationalizable TRS with the stated trust region. "Full trust is optimal
and robustly rationalizable" means: some optimal, robustly rationalizable strategy is a TRS with
trust region `∆(Ω)`; likewise for `{μ₀}`. -/
theorem proposition_4 {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible)
    [Unique D.Θ] (a₁ a₂ : D.A) (hne : a₁ ≠ a₂) (hA : ∀ a : D.A, a = a₁ ∨ a = a₂)
    (hzero : ∀ ω θ, D.u a₁ ω θ = 0) (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (hA2 : Assumption2 τ (actionGain D a₂ default))
    (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    (α ≠ alphaHat τ (actionGain D a₂ default) → ∃ σ : AgentStrat D, IsOptimal D τ α σ) ∧
      (alphaHat τ (actionGain D a₂ default) < α → ∀ σ : AgentStrat D, IsOptimal D τ α σ →
        ∃ (σ' : AgentStrat D) (P : Belief Ω → Belief Ω),
          IsTRS D σ' Set.univ P ∧ IsRR D τ α σ' ∧ Equivalent D τ α σ σ') ∧
      (α < alphaHat τ (actionGain D a₂ default) → ∀ σ : AgentStrat D, IsOptimal D τ α σ →
        ∃ (σ' : AgentStrat D) (P : Belief Ω → Belief Ω),
          IsTRS D σ' {μ₀} P ∧ IsRR D τ α σ' ∧ Equivalent D τ α σ σ') ∧
      (α = alphaHat τ (actionGain D a₂ default) →
        (∃ (σ : AgentStrat D) (P : Belief Ω → Belief Ω), IsOptimal D τ α σ ∧ IsRR D τ α σ ∧
          IsTRS D σ Set.univ P) ∧
        ∃ (σ : AgentStrat D) (P : Belief Ω → Belief Ω), IsOptimal D τ α σ ∧ IsRR D τ α σ ∧
          IsTRS D σ {μ₀} P) := by sorry

end RobustTrust
