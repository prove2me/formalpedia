-- Prove2me | Theorems.hex_81.hex_7e.Thm_RobustTrust_theorem_3
-- name    : RobustTrust.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:25.769211+00:00
-- url     : https://prove2.me/theorems/817ea705-c58c-5eeb-a3c6-0ae42f354d66
-- title:
--   Theorem 3 (Minimal Viable Alignment) — ΔV > 0 iff α > MVA(τ); 1/R ≤ MVA ≤ 1/2; MVA = 1/R when R = |M| < ∞; every α ∈ [1/N, 1/2] is attained
-- statement:
--   Fix the adviser's information $\tau$ (full-support prior $\mu_0$, $R(\tau)\ge2$) and $\alpha\in[0,1]$. (1) Some admissible decision problem has $\Delta V>0$ iff $\alpha>\mathrm{MVA}(\tau)$. (2) For every admissible regular decision problem, $\Delta V>0$ iff $\alpha>\mathrm{MVA}(\tau)$. (3) $1/R(\tau)\le\mathrm{MVA}(\tau)\le1/2$ and $1/N\le1/R(\tau)$. (4) If $M$ is finite and $R(\tau)=|M|$ then $\mathrm{MVA}(\tau)=1/R(\tau)$. (5) For every $\alpha'\in[1/N,1/2]$ there is adviser information $\tau'$ for the same prior $\mu_0$ (Bayes-plausible, barycenter $\mu_0$, with $R(\tau')\ge2$) with $\mathrm{MVA}(\tau')=\alpha'$.
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
--   - encoding: V₀ = sup_σ E_σ[u] in the absence of the adviser → V₀ = U(μ₀) (noAdviceValue); reason: without an adviser a strategy is a private strategy used at the prior belief
--   - reading: '∆V > 0 in some decision problem (equivalently, in any regular decision problem) iff α > MVA(τ)' → (1) (∃ admissible D, ΔV > 0) ↔ α > MVA(τ); (2) for every admissible regular D, ΔV > 0 ↔ α > MVA(τ); reason: both quantifier forms of the sentence; (2) is stated problem by problem, as the proof (Appendix A.4, p. 60) establishes it
--   - reading: Definition 3: P_β(·|m) = μ₀ for every m ∈ M → the constant μ₀ is a version of the posterior P_β(·|m) (equal to μ₀ for almost every message); reason: the posterior is defined only almost surely; Appendix A.4 (p. 58) reads uninformativeness as 'equals the prior almost surely'
--   - encoding: MVA(τ) the smallest upper bound of the admissible α → real sSup over α ∈ [0, 1]; reason: the set contains 0 and lies in [0, 1]
--   - reading: 'for any α ∈ [1/N, 1/2], there exists τ such that MVA(τ) = α' → ∃ τ' adviser information for the model's prior μ₀ (barycenter μ₀) with R(τ') ≥ 2 and MVA(τ') = α'; reason: in the model μ₀ is fixed and τ is Bayes-plausible for it, so τ ranges over the adviser informations of the given (Ω, μ₀) (MVA depends on τ only through the signal matrix Π, Appendix A.4, p. 54); R ≥ 2 is the section's standing assumption and holds automatically since MVA(τ') ≤ 1/2 < 1
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Theorem 3, p. 23 (PDF 24); proof Appendix A.4

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Theorem 3 (Minimal Viable Alignment) (arXiv:2602.09490v3, Theorem 3, p. 23 (PDF 24); proof
Appendix A.4). With the adviser's information `τ` fixed and `R(τ) ≥ 2`:
(1) the agent strictly benefits from the adviser, `ΔV > 0`, in some decision problem iff
`α > MVA(τ)`; (2) equivalently, in any regular decision problem, `ΔV > 0` iff `α > MVA(τ)`;
(3) `MVA(τ) ∈ [1/R(τ), 1/2] ⊆ [1/N, 1/2]`; (4) if `R(τ) = |M| < ∞` then `MVA(τ) = 1/R(τ)`;
(5) for any `α' ∈ [1/N, 1/2]` there is an adviser information `τ'` (for the same prior `μ₀`)
with `MVA(τ') = α'`.

**Formalization Note.** "Decision problem" ranges over all admissible `(Θ, f, A, u)` (compact
metric `Θ`, `A`, `u` continuous in `a` with an integrable envelope) with `Ω` fixed; `N = |Ω|`.
Clause (2) is stated for each regular decision problem. In (5), `τ'` is Bayes-plausible for
the model's fixed prior `μ₀` (barycenter `μ₀`) and satisfies the standing assumption
`R(τ') ≥ 2`. -/
theorem theorem_3 {Ω : Type} [Fintype Ω] (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (hR : 2 ≤ adviceRank τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    ((∃ D : DecisionProblem Ω, D.IsAdmissible ∧ 0 < valueOfAdvice D τ μ₀ α) ↔ mva τ μ₀ < α) ∧
      (∀ D : DecisionProblem Ω, D.IsAdmissible → IsRegular D →
        (0 < valueOfAdvice D τ μ₀ α ↔ mva τ μ₀ < α)) ∧
      (1 / (adviceRank τ : ℝ) ≤ mva τ μ₀ ∧ mva τ μ₀ ≤ 1 / 2 ∧
        1 / (Fintype.card Ω : ℝ) ≤ 1 / (adviceRank τ : ℝ)) ∧
      ((adviserSupport τ).Finite → adviceRank τ = (adviserSupport τ).ncard →
        mva τ μ₀ = 1 / (adviceRank τ : ℝ)) ∧
      ∀ α' ∈ Icc (1 / (Fintype.card Ω : ℝ)) (1 / 2),
        ∃ τ' : Measure (Belief Ω),
          IsAdviserInfo μ₀ τ' ∧ 2 ≤ adviceRank τ' ∧ mva τ' μ₀ = α' := by sorry

end RobustTrust
