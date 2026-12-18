-- Prove2me | Theorems.hex_5b.hex_42.Thm_StochOptCoupling_lemma_3
-- name    : StochOptCoupling.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:27.798838+00:00
-- url     : https://prove2.me/theorems/5b4245c8-94f1-529d-8365-a7d880304087
-- title:
--   Lemma 3 — every stochastic orbit K_µ is weak-* closed, hence compact
-- statement:
--   Let $X$ be compact Polish and $C$ satisfy the standing assumptions of Section 2. For every $\mu\in\Delta(X)$ the set $K_\mu=\{\nu\in\Delta(X):\nu\preceq_C\mu\}$ is closed, and hence compact, in $\Delta(X)$.
--
--   Differences from the source:
--   - encoding: Δ(X) with the weak-* topology; measurable Markov kernels P, P∗µ and P∗δ_x → ProbabilityMeasure X with Mathlib's topology of weak convergence; ProbabilityTheory.Kernel X X with IsMarkovKernel, P ∘ₘ µ and P x; reason: on a compact Polish space these are the same objects (P∗δ_x = P(·|x))
--   - encoding: C a convex cone of bounded usc functions with (i)-(iv) of Section 2 (p. 11, footnotes 6-7) → IsTestCone C; (iv) asks the pointwise limit of the decreasing sequence to be a bounded function; reason: for a decreasing sequence from a bounded member, a bounded limit is the same as a uniform bound
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Lemma 3, p. 51 (PDF 51)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_68.hex_62.Def_StochOptCoupling_StochOpt

open MeasureTheory ProbabilityTheory Filter Topology

namespace StochOptCoupling

/-- **Lemma 3** (arXiv:2603.11448v1, Lemma 3, p. 51). For every `μ ∈ Δ(X)`, the orbit
`K_μ = {ν ∈ Δ(X) : ν ⪯_C μ}` is closed in the weak-* topology, hence compact. -/
theorem lemma_3 {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (C : Set (X → ℝ)) (hC : IsTestCone C)
    (μ : ProbabilityMeasure X) :
    IsClosed (orbit C μ) ∧ IsCompact (orbit C μ) := by sorry

end StochOptCoupling
