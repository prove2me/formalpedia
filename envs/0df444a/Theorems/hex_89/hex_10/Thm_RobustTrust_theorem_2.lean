-- Prove2me | Theorems.hex_89.hex_10.Thm_RobustTrust_theorem_2
-- name    : RobustTrust.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:40:29.657485+00:00
-- url     : https://prove2.me/theorems/89101d70-7f69-56e3-baec-ee29e854e33b
-- title:
--   Theorem 2 (Robust Rationalizability) — a robustly rationalizable strategy exists
-- statement:
--   In the general model, for every $\alpha\in[0,1]$, there is a robustly rationalizable strategy: an agent strategy $\sigma^*$, an adversarial strategy $\beta^*:M\to\Delta(M)$ of the misaligned adviser against it, and a version of the interim belief $P_{\beta^*}(\cdot\mid m)$ at which $\hat\sigma^*(m)$ is Bayes-optimal for every $m\in M$.
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
--   - reading: Definition 2: σ̂*(m) Bayes-optimal at the interim belief P_β*(·|m) for all m ∈ M → some measurable version p of the posterior (∫_A p(m)(ω) q(dm) = ν_ω(A) for every measurable A, q the message law) with σ̂*(m) Bayes-optimal at p(m) for every m ∈ M; β* adversarial among all reporting strategies and β*(M | s) = 1 for s ∈ M; reason: P_β*(·|m) is a Radon–Nikodym derivative defined only q-almost surely (Appendix A.3, p. 52); the proof of Theorem 2 constructs such a version
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Theorem 2, p. 19 (PDF 20); proof Appendices A.1, A.3

import Mathlib
import Definitions.hex_1d.hex_08.Def_RobustTrust_Rationalizable
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Theorem 2 (Robust Rationalizability) (arXiv:2602.09490v3, Theorem 2, p. 19 (PDF 20); proof
Appendices A.1 and A.3). A robustly rationalizable strategy exists: some agent strategy `σ*`
admits an adversarial strategy `β* : M → ∆(M)` of the misaligned adviser and a version of the
interim belief `P_{β*}(· | m)` at which `σ̂*(m)` is Bayes-optimal for every `m ∈ M`. -/
theorem theorem_2 {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible) (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ σ : AgentStrat D, IsRR D τ α σ := by sorry

end RobustTrust
