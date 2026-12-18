-- Prove2me | Theorems.hex_84.hex_99.Thm_PersuadeLearn_lemma_1
-- name    : PersuadeLearn.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:39.306029+00:00
-- url     : https://prove2.me/theorems/84999fb0-d0e6-5c29-9d9b-dfa177f2a122
-- title:
--   Lemma 1 — problem (2) equals the mass-elimination problem
-- statement:
--   Let $X$ be the Markovian martingale with $X_1\sim\mu_1$ and kernels $\sigma_t$, $T\in\mathbb N\cup\{\infty\}$, and admissible weights $w$. (a) For every randomized stopping rule $\tau\in\mathcal T$, the sequences $\mu_t=P_{X_t}[\cdot\mid\tau\ge t]P[\tau\ge t]$ and $\nu_t=P_{X_t}[\cdot\mid\tau=t]P[\tau=t]$ satisfy $\mu_1$ = law of $X_1$, $\nu_t\le\mu_t$, $\int x\,d\nu_t\ge l|\nu_t|$ and $\mu_{t+1}=\sigma_t\circ(\mu_t-\nu_t)$; the objective $\sum_t|\nu_t|w_t$ equals the rule's utility $\sum_tP(\tau=t)w_t$. (b) Conversely every sequence satisfying these constraints is obtained in this way from some $\tau\in\mathcal T$. (c) Hence $V^*$ equals the optimal value of the mass-elimination problem.
--
--   Differences from the source:
--   - generalization: standing assumption π < l (p. 7) → not assumed; reason: the equivalence does not use it; the case π < l is included
--   - reading: w_t "a decreasing sequence" with w_{T+1} = 0 → w nonnegative and nonincreasing on the horizon, and w_t → 0 when T = ∞; reason: Example 1 allows w_2 = w_1; w_{T+1} = 0 with T = ∞ is the limit condition
--   - encoding: E[X_t | τ = t] ≥ l (and = l in Definition 3) → E[X_t ; τ = t] ≥ l·P(τ = t) (resp. =), so periods with P(τ = t) = 0 are allowed; reason: the conditional expectation is undefined on null events; Appendix C treats ν_t = 0 as an interval step
--   - encoding: martingale X with kernels σ_t and randomized stopping rules τ_t(x_1,…,x_t) → path law built by Ionescu–Tulcea from X_1 ∼ μ_1 and σ_t; τ_t a measurable [0,1]-valued function of the path depending only on X_1,…,X_t; P(τ = t) and the law of X_t on {τ = t} via the survival product; reason: same objects; the joint law of (τ, X) is determined by the hazards τ_t
--   - reading: "an equivalent reformulation" → the forward map (a), the converse (b) and equality of the optimal values (c); reason: this is what the proof (p. 31) establishes
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Lemma 1, p. 9 (PDF 9); proof p. 31

import Mathlib
import Definitions.hex_f5.hex_c2.Def_PersuadeLearn_Stopping

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Lemma 1 (Arieli, Babichenko, Shaiderman, Shi, *Persuading while Learning*,
arXiv:2407.13964v1, Lemma 1, p. 9 (PDF 9); proof p. 31). The sender's problem (2) over
randomized stopping rules satisfying (1) is equivalent to the mass-elimination problem: maximize
`∑_t |ν_t| w_t` subject to `μ_1` the law of `X_1`, `ν_t ≤ μ_t`, `ν̄_t ≥ l` and
`μ_{t+1} = σ_t ∘ (μ_t − ν_t)`. Precisely: (a) every rule `τ ∈ 𝒯` induces the feasible sequence
`μ_t = P_{X_t}[· | τ ≥ t] P[τ ≥ t]`, `ν_t = P_{X_t}[· | τ = t] P[τ = t]` (whose objective is the
rule's utility, by definition of `ruleValue`); (b) every feasible sequence arises in this way
from some `τ ∈ 𝒯`; (c) the two optimal values coincide.

**Formalization Note.** Finite horizons and `T = ∞` are both covered (`T : ℕ∞`). The IC
constraint and `ν̄_t ≥ l` are read multiplicatively (zero-probability periods allowed). The
standing assumption `π < l` is not used. -/
theorem lemma_1 (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞)
    (hσ : IsMartingaleKernels T σ) (w : ℕ → ℝ) (hw : IsAdmissibleWeights T w) :
    (∀ τ, IsFeasibleRule l μ₁ σ T τ →
        IsFeasibleSeq l μ₁ σ T (contLaw μ₁ σ τ) (stopLaw μ₁ σ τ)) ∧
      (∀ μ ν : ℕ → Measure Belief, IsFeasibleSeq l μ₁ σ T μ ν →
        ∃ τ, IsFeasibleRule l μ₁ σ T τ ∧
          ∀ t, InHorizon T t → contLaw μ₁ σ τ t = μ t ∧ stopLaw μ₁ σ τ t = ν t) ∧
      senderValue l μ₁ σ T w = measValue l σ T w μ₁ := by sorry

end PersuadeLearn
