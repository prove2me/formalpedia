-- Prove2me | Theorems.hex_94.hex_73.Thm_StochOptCoupling_corollary_3
-- name    : StochOptCoupling.corollary_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:27.823809+00:00
-- url     : https://prove2.me/theorems/947371be-ca5b-54d6-b4e2-91cbedb99fb3
-- title:
--   Corollary 3 (Reduction of Nested Optimization) — under min-closure some solution has µ ∈ ext(M) and ν ∈ ext(X⋆_f(µ))
-- statement:
--   Let $X$ be compact Polish and $C$ a min-closed cone satisfying the standing assumptions of Section 2. Consider any (Nested Optimization): a bounded upper semicontinuous $f$, a nonempty closed convex $M\subseteq\Delta(X)$, and a functional $W$ that is continuous and quasi-convex on $G^M_f$. Then some $(\mu,\nu)$ solves (Nested Optimization), i.e. maximizes $W$ over $G^M_f$, with $\mu\in\operatorname{ext}(M)$ and $\nu\in\operatorname{ext}(X^\star_f(\mu))$.
--
--   Differences from the source:
--   - encoding: Δ(X) with the weak-* topology; measurable Markov kernels P, P∗µ and P∗δ_x → ProbabilityMeasure X with Mathlib's topology of weak convergence; ProbabilityTheory.Kernel X X with IsMarkovKernel, P ∘ₘ µ and P x; reason: on a compact Polish space these are the same objects (P∗δ_x = P(·|x))
--   - encoding: C a convex cone of bounded usc functions with (i)-(iv) of Section 2 (p. 11, footnotes 6-7) → IsTestCone C; (iv) asks the pointwise limit of the decreasing sequence to be a bounded function; reason: for a decreasing sequence from a bounded member, a bounded limit is the same as a uniform bound
--   - reading: affine maps, convex sets and extreme points of subsets of Δ(X) (and of Δ(X)×Δ(X), Δ(X)^n) → defined through the mixture relation ρ = t µ + (1 − t) ν on the underlying measures (componentwise, with a common weight, for pairs and families); reason: Δ(X) is a convex subset of the space of signed measures, not a vector space; these are the usual notions in that space
--   - reading: W : G^M_f → ℝ continuous and quasi-convex → W defined on Δ(X)×Δ(X), continuous on G^M_f, with W(c) ≤ max(W a, W b) whenever c ∈ G^M_f is a mixture of a, b ∈ G^M_f; reason: only the values of W on G^M_f enter the problem
--   - encoding: any (Nested Optimization) over a closed convex M → M closed, convex and nonempty; reason: for empty M the problem has no feasible pair and no solution; nonemptiness only excludes this undefined case
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Corollary 3, p. 17 (PDF 17)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_68.hex_62.Def_StochOptCoupling_StochOpt

open MeasureTheory ProbabilityTheory Filter Topology

namespace StochOptCoupling

/-- **Corollary 3 (Reduction of Nested Optimization)** (arXiv:2603.11448v1, Corollary 3, p. 17). Let
`C` be min-closed. For every (Nested Optimization) problem, given by a bounded upper semicontinuous `f`,
a nonempty closed convex `M ⊆ Δ(X)` and a continuous quasi-convex `W` on `G^M_f`, there is a solution
`(μ, ν)` with `μ ∈ ext(M)` and `ν ∈ ext(X⋆_f(μ))`. -/
theorem corollary_3 {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (C : Set (X → ℝ)) (hC : IsTestCone C)
    (hmin : MinClosed C) (f : X → ℝ) (hf : IsBddUSC f) (M : Set (ProbabilityMeasure X))
    (hMc : IsClosed M) (hMconv : MixConvex IsMix M) (hMne : M.Nonempty)
    (W : ProbabilityMeasure X × ProbabilityMeasure X → ℝ)
    (hWc : ContinuousOn W (solGraph C f M)) (hWq : QuasiconvexOnPairs (solGraph C f M) W) :
    ∃ p : ProbabilityMeasure X × ProbabilityMeasure X, IsNestedSolution C f M W p ∧
      MixExtreme IsMix M p.1 ∧ MixExtreme IsMix (solSet C f p.1) p.2 := by sorry

end StochOptCoupling
