-- Prove2me | Theorems.hex_bb.hex_7e.Thm_StochOptCoupling_corollary_1
-- name    : StochOptCoupling.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:27.950282+00:00
-- url     : https://prove2.me/theorems/bb7efbff-697a-5a78-973c-3dd5b93c1e9d
-- title:
--   Corollary 1 (Pointwise Optimization and Envelope) — under min-closure V⋆_f(µ) = ∫ V⋆_f(δ_x) µ(dx) = ∫ f̄ dµ
-- statement:
--   Let $X$ be compact Polish and $C$ a min-closed cone satisfying the standing assumptions of Section 2. For every bounded upper semicontinuous $f$ and every $\mu\in\Delta(X)$,
--   $$V^\star_f(\mu)=\int_X V^\star_f(\delta_x)\,\mu(dx)=\int_X\bar f(x)\,\mu(dx),$$
--   where $\bar f$ is the $C$-envelope of $f$.
--
--   Differences from the source:
--   - encoding: Δ(X) with the weak-* topology; measurable Markov kernels P, P∗µ and P∗δ_x → ProbabilityMeasure X with Mathlib's topology of weak convergence; ProbabilityTheory.Kernel X X with IsMarkovKernel, P ∘ₘ µ and P x; reason: on a compact Polish space these are the same objects (P∗δ_x = P(·|x))
--   - encoding: C a convex cone of bounded usc functions with (i)-(iv) of Section 2 (p. 11, footnotes 6-7) → IsTestCone C; (iv) asks the pointwise limit of the decreasing sequence to be a bounded function; reason: for a decreasing sequence from a bounded member, a bounded limit is the same as a uniform bound
--   - reading: f in the optimization problems ("for all f") → every bounded upper semicontinuous f : X → ℝ; reason: Section 2 (p. 12) fixes the objective as a bounded usc f
--   - encoding: V⋆_f(µ) = max over ν ⪯_C µ of ∫ f dν → valueFn C f µ = sSup of the values ∫ f dν over the orbit; reason: the set is nonempty (µ ⪯_C µ) and bounded for bounded f; the maximum is attained (Lemma 3), so max = sup
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Corollary 1, p. 17 (PDF 17)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_68.hex_62.Def_StochOptCoupling_StochOpt

open MeasureTheory ProbabilityTheory Filter Topology

namespace StochOptCoupling

/-- **Corollary 1 (Pointwise Optimization and Envelope)** (arXiv:2603.11448v1, Corollary 1, p. 17).
If `C` is min-closed, then for every bounded upper semicontinuous `f` and every `μ ∈ Δ(X)`,
`V⋆_f(μ) = ∫ V⋆_f(δ_x) μ(dx) = ∫ f̄(x) μ(dx)`, where `f̄` is the `C`-envelope of `f`. -/
theorem corollary_1 {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (C : Set (X → ℝ)) (hC : IsTestCone C)
    (hmin : MinClosed C) (f : X → ℝ) (hf : IsBddUSC f) (μ : ProbabilityMeasure X) :
    valueFn C f μ = ∫ x, valueFn C f (diracPM x) ∂(μ : Measure X) ∧
      ∫ x, valueFn C f (diracPM x) ∂(μ : Measure X) = ∫ x, envelope C f x ∂(μ : Measure X) := by sorry

end StochOptCoupling
