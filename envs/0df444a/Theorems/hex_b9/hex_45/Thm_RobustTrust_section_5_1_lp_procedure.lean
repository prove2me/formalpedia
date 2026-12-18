-- Prove2me | Theorems.hex_b9.hex_45.Thm_RobustTrust_section_5_1_lp_procedure
-- name    : RobustTrust.section_5_1_lp_procedure
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:32.550477+00:00
-- url     : https://prove2.me/theorems/b945a427-ef58-5fbe-a85e-290e8e661859
-- title:
--   Section 5.1 — V* is the value of the primal and dual LPs; saddle point; Bayes-optimality at μ̂_j; optimal TRS with T^imp; the enlarged region T
-- statement:
--   Finite $\Theta$, $A$, $M=\{\mu_1,\dots,\mu_I\}$ with $\tau_i>0$, and $\alpha\in(0,1)$. (1) $V^*$ of the model (messages unrestricted) equals the value of (P), which equals the value of (D), and both have optimal solutions. For every optimal $(\sigma^*,U^*)$ of (P) and $(\beta^*,\bar U^*)$ of (D): (2) they form a saddle point of the game with messages in $M$; (3) $\sigma^*_j$ is Bayes-optimal at $\hat\mu_j$; (4) some optimal TRS has trust region $T^{imp}=\{\hat\mu_j\}$; (5) $T^{imp}\subseteq T$; every set of beliefs each having a Bayes-optimal profile meeting all guarantees $U^*_i$ lies in $T$; a strategy selecting at every message a payoff-maximizing profile among those Bayes-optimal somewhere and meeting the guarantees exists, and every such strategy is optimal; some optimal TRS has trust region $T$; and $T$ is connected.
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
--   - reading: Definition 1's clauses for m ∈ T and m ∉ T ('for all' read 'for almost all', fn. 6) → both clauses at every message m ∈ ∆(Ω); P : ∆(Ω) → T an arbitrary function; reason: the misaligned adviser may send any message, so no message is negligible; the proof of Theorem 1 constructs the clauses at every message; Definition 1 does not ask P to be measurable
--   - encoding: finite M = {μ₁, …, μ_I} with τ_i = τ(μ_i) > 0 → τ = ∑ τ_i δ_{μ_i}, μ_i distinct, ∑ τ_i = 1, ∑ τ_i μ_i = μ₀ of full support (IsFiniteAdvice); reason: the finite-support adviser information
--   - encoding: f(θ | ω) for finite Θ → (f ω).real {θ}; reason: the probability of the type θ
--   - encoding: 'V* = max (P)', 'V* = min (D)' → V* = sSup of (P)'s objective over feasible points = sInf of (D)'s; existence of optimal solutions; reason: the max/min written as value plus attainment
--   - reading: 'an optimal primal–dual pair (σ*, U*) and (β*, Ū*) form a saddle point' → lpGamePayoff(σ, β*) ≤ lpGamePayoff(σ*, β*) ≤ lpGamePayoff(σ*, β) for all strategy matrices σ and reporting matrices β; reason: the saddle point of the finite game whose value the LPs compute (messages in M)
--   - reading: 'T is the largest, in the sense of inclusion, set of beliefs containing T^imp that preserves the agent's payoff conditional on misalignment' → every set S of beliefs each of which has a Bayes-optimal profile meeting every guarantee U*_i satisfies S ⊆ T; reason: declared reading of 'preserves the payoff conditional on misalignment'
--   - reading: 'selecting a payoff-maximizing response from this enlarged set at every message … remains optimal'; T is an enlarged trust region → a selection strategy exists; every strategy whose payoff map selects, at each m, a maximizer of m · w over the profiles Bayes-optimal somewhere and meeting the guarantees is optimal; some optimal TRS has trust region T; reason: the selection and the 'enlarged trust region' of pp. 31, 33
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Section 5.1, pp. 31–33 (PDF 32–34)

import Mathlib
import Definitions.hex_4e.hex_f3.Def_RobustTrust_LP
import Definitions.hex_da.hex_6e.Def_RobustTrust_TrustRegion
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Section 5.1, the linear-programming procedure (arXiv:2602.09490v3, Section 5.1, pp. 31–33
(PDF 32–34)). Finite `Θ`, `A` and `M = {μ₁, …, μ_I}` with `τ_i > 0`, and `α ∈ (0, 1)`:
(1) `V*` of the model (the misaligned adviser may send any message in `∆(Ω)`) is the value of the
primal LP (P), which equals the value of the dual LP (D), and both have optimal solutions;
(2) any optimal primal–dual pair `(σ*, U*)`, `(β*, Ū*)` is a saddle point of the game with
messages in `M`; (3) the private strategy prescribed by `σ*` after `μ_j` is Bayes-optimal at the
interim belief `μ̂_j` of (10); (4) some optimal TRS has the trust region `T^imp = {μ̂_1, …, μ̂_I}`;
(5) the enlarged set `T = {μ : ∃ w ∈ W Bayes-optimal at μ with μ_i · w ≥ U*_i ∀ i}` contains
`T^imp`, is the largest set of beliefs that preserves the guarantees `U*_i`, a payoff-maximizing
selection from it exists, every such selection is optimal, it is the trust region of an optimal
TRS, and `T` is connected.

**Formalization Note.** "Largest set preserving the agent's payoff conditional on misalignment"
is read as: every set of beliefs each of which has a Bayes-optimal profile meeting every
guarantee `U*_i` is contained in `T`. -/
theorem section_5_1_lp_procedure {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω)
    (hD : D.IsAdmissible) [Fintype D.Θ] [Fintype D.A] {I : ℕ} (μ₀ : Belief Ω)
    (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (hfin : IsFiniteAdvice μ₀ μs τw) (α : ℝ)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    optValue D (finiteTau μs τw) α = lpPrimalValue D μs τw α ∧
      lpPrimalValue D μs τw α = lpDualValue D μs τw α ∧
      (∃ σv Uv, IsPrimalOptimal D μs τw α σv Uv) ∧
      (∃ βv Ub, IsDualOptimal D μs τw α βv Ub) ∧
      ∀ σv Uv βv Ub, IsPrimalOptimal D μs τw α σv Uv → IsDualOptimal D μs τw α βv Ub →
        ((∀ σv', IsStrategyMatrix D σv' →
            lpGamePayoff D μs τw α σv' βv ≤ lpGamePayoff D μs τw α σv βv) ∧
          ∀ βv', IsReportMatrix βv' →
            lpGamePayoff D μs τw α σv βv ≤ lpGamePayoff D μs τw α σv βv') ∧
        (∀ (j : Fin I) (μ : Belief Ω), μ.1 = interimBelief μs τw α βv j →
            IsBayesOptimalProfile D μ (lpProfile D σv j)) ∧
        (∃ (σ : AgentStrat D) (P : Belief Ω → Belief Ω), IsOptimal D (finiteTau μs τw) α σ ∧
            IsTRS D σ (implementedSet μs τw α βv) P) ∧
        implementedSet μs τw α βv ⊆ guaranteeRegion D μs Uv ∧
        (∀ S : Set (Belief Ω), (∀ μ ∈ S, ∃ w, IsBayesOptimalProfile D μ w ∧
            ∀ i, Uv i ≤ dot (μs i).1 w) → S ⊆ guaranteeRegion D μs Uv) ∧
        (∃ σ : AgentStrat D, ∀ m, stratProfile D σ m ∈ guaranteeProfiles D μs Uv ∧
            ∀ w ∈ guaranteeProfiles D μs Uv, dot m.1 w ≤ dot m.1 (stratProfile D σ m)) ∧
        (∀ σ : AgentStrat D, (∀ m, stratProfile D σ m ∈ guaranteeProfiles D μs Uv ∧
            ∀ w ∈ guaranteeProfiles D μs Uv, dot m.1 w ≤ dot m.1 (stratProfile D σ m)) →
              IsOptimal D (finiteTau μs τw) α σ) ∧
        (∃ (σ : AgentStrat D) (P : Belief Ω → Belief Ω), IsOptimal D (finiteTau μs τw) α σ ∧
            IsTRS D σ (guaranteeRegion D μs Uv) P) ∧
        IsConnected (guaranteeRegion D μs Uv) := by sorry

end RobustTrust
