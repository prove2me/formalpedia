-- Prove2me | Theorems.hex_d0.hex_29.Thm_ShortPathDequant_theorem_2_1
-- name    : ShortPathDequant.theorem_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:06.468+00:00
-- url     : https://prove2.me/theorems/d0290604-81cc-51e8-ada9-8c998534fcc1
-- title:
--   Abstract conditioning-and-search principle
-- statement:
--   Let $\Omega_n$ be a finite search space and $T\subseteq\Omega_n$, let $\mu$ be a probability distribution supported on $T$, and let $f:\Omega_n\to\{0,1\}$ be a target predicate. Suppose that:
--
--   1. a randomized sampler, using fresh independent randomness at each invocation, outputs $x\sim\mu$ at expected cost at most $\tau_{\mathrm{samp}}$;
--   2. for each $x\in T$ the region $N(x)\subseteq\Omega_n$ can be exhaustively searched at cost at most $\tau_{\mathrm{search}}$;
--   3. there are $S\subseteq T$ and $x^*$ with $f(x^*)=1$ and $x^*\in N(x)$ for every $x\in S$;
--   4. $\mu(S)\ge\beta>0$.
--
--   Then the algorithm that repeatedly samples $x\sim\mu$ and searches $N(x)$ until it finds some $y$ with $f(y)=1$ has expected running time
--   $$\mathbb E[\text{time}]\le\frac{\tau_{\mathrm{samp}}+\tau_{\mathrm{search}}}{\beta}.$$
--
--   This is the abstract principle behind every algorithm of the paper: exact optimization reduces to sampling from a conditioning set and to the mass of its successful part.
--
--   **Formalization Note** The $i$-th sampler call is a pair $(X_i,C_i)$ of a sample and its random cost, and the pairs are mutually independent. The cost may depend on the sample within a call.
--
--   Differences from the source:
--   - generalization: each sampler invocation has expected running time τ_samp(n) → E[C_i] ≤ τ_samp for every i (sampler costs need not be identically distributed); reason: an upper bound is all the proof uses; the printed case is a special case
--   - generalization: O((τ_samp + τ_search)/β_n) → at most (τ_samp + τ_search)/β_n (constant 1); reason: the proof gives constant 1; the explicit bound implies the O-bound
--   - encoding: T polynomial-time testable, f polynomial-time computable, running times → costs as parameters: sampler costs C_i, search costs bounded by τ_search on T; the running time is the sum of the costs of the executed iterations, in [0, ∞]; reason: Lean has no machine model; polynomial-time testability and computability enter only through these costs
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Theorem 2.1, p. 8 (PDF 10)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Theorem 2.1** (Abstract conditioning-and-search principle), arXiv:2604.12131v1, p. 8 (PDF 10).

`Ω_n` is the finite type `α`, `T ⊆ Ω_n`, `μ` a probability distribution supported on `T`, `f` the
target predicate. The sampler's `i`-th invocation outputs `X i ∼ μ` at random cost `C i` with
`E[C i] ≤ τ_samp`; the pairs `(X i, C i)` are mutually independent (fresh randomness per call; the
cost may depend on the sample within a call). Searching `N(x)` costs `searchCost x ≤ τ_search` for
`x ∈ T`. If `S ⊆ T`, `f(x*) = 1`, `x* ∈ N(x)` for every `x ∈ S` and `μ(S) ≥ β > 0`, then the
expected total running time of "repeat: sample `x ∼ μ`, search `N(x)`, until some `y` with
`f(y) = 1` is found" is at most `(τ_samp + τ_search)/β` (the paper's `O(·)` with constant `1`). -/
theorem theorem_2_1 {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (T : Finset α) (μ : Measure α) [IsProbabilityMeasure μ] (hμT : μ (↑T)ᶜ = 0)
    (f : α → Bool) (region : α → Finset α) (searchCost : α → ℝ≥0∞) (τsamp τsearch : ℝ≥0∞)
    (hsearch : ∀ x ∈ T, searchCost x ≤ τsearch)
    (S : Finset α) (hST : S ⊆ T) (xstar : α) (hfx : f xstar = true)
    (hreg : ∀ x ∈ S, xstar ∈ region x)
    (β : ℝ≥0∞) (hβ : 0 < β) (hμS : β ≤ μ ↑S)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → α) (C : ℕ → Ω → ℝ≥0∞) (hX : ∀ i, Measurable (X i))
    (hC : ∀ i, Measurable (C i))
    (hind : iIndepFun (fun i ω => (X i ω, C i ω)) P) (hlaw : ∀ i, P.map (X i) = μ)
    (hcost : ∀ i, ∫⁻ ω, C i ω ∂P ≤ τsamp) :
    ∫⁻ ω, csSteps region f searchCost (fun i => X i ω) (fun i => C i ω) ∂P
      ≤ (τsamp + τsearch) / β := by sorry

end ShortPathDequant
