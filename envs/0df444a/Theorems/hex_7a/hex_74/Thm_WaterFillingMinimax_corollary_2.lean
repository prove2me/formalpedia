-- Prove2me | Theorems.hex_7a.hex_74.Thm_WaterFillingMinimax_corollary_2
-- name    : WaterFillingMinimax.corollary_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:22:32.701123+00:00
-- url     : https://prove2.me/theorems/7a74c612-da43-5b38-9eef-3ef3f6910b8c
-- title:
--   Corollary 2 — water-filling minimizes worst-case $\alpha$-regret among randomized policies for symmetric concave/convex objectives
-- statement:
--   Fix $n,m$, $q>0$, $\alpha>0$, and a randomized allocation policy $\mathcal A$. Then:
--   1. for every symmetric concave $f:\mathbb R^n_{\ge0}\to\mathbb R_{\ge0}$, $\mathrm{Reg}^{\max}_{(n,m,q),\alpha,f}(\mathrm{WF})\le\mathrm{Reg}^{\max}_{(n,m,q),\alpha,f}(\mathcal A)$;
--   2. for every symmetric convex $g:\mathbb R^n_{\ge0}\to\mathbb R_{\ge0}$, $\mathrm{Reg}^{\min}_{(n,m,q),\alpha,g}(\mathrm{WF})\le\mathrm{Reg}^{\min}_{(n,m,q),\alpha,g}(\mathcal A)$.
--
--   Differences from the source:
--   - encoding: the two claims joined by 'or' (Schur-concave f maximized, or Schur-convex g minimized) → the conjunction of the two claims; reason: the paper states both claims
--   - encoding: max_{ℓ∈Δ(E)} f(ℓ), min_{ℓ∈Δ(E)} g(ℓ), sup over E of the costs → ⨆ / ⨅ in EReal (optMax, optMin, regMax, regMin); reason: the maximum is attained at OPT(E) for Schur-monotone objectives (Fact 2); EReal avoids junk values of real sSup
--   - encoding: Reg of a deterministic policy (WF) → detRegMax/detRegMin: the randomized regret on the one-point space Unit with the Dirac measure; reason: a deterministic policy is the randomized policy with a trivial seed space
--   - encoding: objective f : ℝⁿ_{≥0} → ℝ_{≥0} → f : (Fin n → ℝ) → ℝ with NonnegObjective f and Schur/symmetry/concavity conditions on the orthant only; reason: values off the orthant are never used; same objectives
--   - encoding: (possibly randomized) allocation policy A, E[·] over its randomness → probability space (Ω, μ) with a deterministic non-anticipating policy A ω for each ω and ω ↦ A_ω(E) measurable for every E (IsRandPolicy); E[·] is the Bochner integral; reason: a mixed policy; behavioural randomization is equivalent; measurability makes E[A(E)] defined
--   - encoding: a policy maps the current node and the history of arrivals and decisions to a feasible allocation → PolicyFn n = History n → Request n → ℝⁿ with IsPolicy: the allocation is in Δ(N, q) for every playable request after every history; reason: non-anticipating by construction; requiring feasibility also after unreachable histories loses no policy (extend it arbitrarily feasibly)
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: E ∈ E_{n,m,q}: N_t ⊆ [n], q_t > 0, Σ_t q_t = q → InSeqClass: additionally N_t ≠ ∅; reason: Δ(N_t, q_t) = ∅ when N_t = ∅ and q_t > 0, so such a node is unplayable (Observation 1 assumes N ≠ ∅); excludes no playable sequence
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Corollary 2, p. 10

import Mathlib
import Definitions.hex_e1.hex_9f.Def_WaterFillingMinimax_Regret

open Finset MeasureTheory RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Corollary 2** (Randomized Minimax Optimality of WF; Banerjee, Deo-Campo Vuong and
Kleinberg, *Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Corollary 2,
p. 10). For any `n, m`, `q > 0`, `α > 0`, any symmetric and concave `f : ℝⁿ_{≥0} → ℝ_{≥0}` and any
randomized allocation policy `A`, `Reg^max_{(n,m,q),α,f}(WF) ≤ Reg^max_{(n,m,q),α,f}(A)`; for any
symmetric and convex `g : ℝⁿ_{≥0} → ℝ_{≥0}`, `Reg^min_{(n,m,q),α,g}(WF) ≤ Reg^min_{(n,m,q),α,g}(A)`.

Formalization Note: the randomized policy's regret uses the Bochner expectation `E[f(A(E))]` over
its probability space; symmetry, concavity and convexity are on the orthant `ℝⁿ_{≥0}`. The "or"
is the conjunction of the two claims. -/
theorem corollary_2 {n m : ℕ} {q α : ℝ} (hq : 0 < q) (hα : 0 < α) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → PolicyFn n)
    (hA : IsRandPolicy μ A) :
    (∀ f : (Fin n → ℝ) → ℝ, SymmetricOn f → ConcaveOn ℝ (orthant n) f → NonnegObjective f →
      detRegMax n m q α f wfPolicy ≤ regMax n m q α f μ A) ∧
    (∀ g : (Fin n → ℝ) → ℝ, SymmetricOn g → ConvexOn ℝ (orthant n) g → NonnegObjective g →
      detRegMin n m q α g wfPolicy ≤ regMin n m q α g μ A) := by sorry

end WaterFillingMinimax
