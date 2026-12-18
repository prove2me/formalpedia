-- Prove2me | Theorems.hex_b7.hex_ae.Thm_StochOptCoupling_lemma_7
-- name    : StochOptCoupling.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:21.25806+00:00
-- url     : https://prove2.me/theorems/b7aeda39-4208-562a-9a6f-6f9171e2d8fc
-- title:
--   Lemma 7 — for a regular kernel set P, M(µ) = {P∗µ : P ∈ P} is compact and convex
-- statement:
--   Let $X$ be compact Polish and $\mathcal P$ a regular set of kernels. For every $\mu\in\Delta(X)$, the set $M(\mu)=\{P*\mu:P\in\mathcal P\}$ is a compact and convex subset of $\Delta(X)$.
--
--   Differences from the source:
--   - generalization: X = Δ(Ω) with Ω compact Polish (Section 4, p. 23) → an arbitrary compact Polish space X; reason: Δ(Ω) is compact Polish, and the statement and proof never use its simplex structure; taking X = Δ(Ω) recovers the paper's statement
--   - encoding: sets of kernels P ⊆ 𝒫₀, convexity of P → Set (Kernel X X) with membership in 𝒫₀ stated as IsMarkovKernel; convexity of the kernel set is pointwise mixing x ↦ t P(·|x) + (1 − t) Q(·|x); reason: same objects
--   - reading: affine maps, convex sets and extreme points of subsets of Δ(X) (and of Δ(X)×Δ(X), Δ(X)^n) → defined through the mixture relation ρ = t µ + (1 − t) ν on the underlying measures (componentwise, with a common weight, for pairs and families); reason: Δ(X) is a convex subset of the space of signed measures, not a vector space; these are the usual notions in that space
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Lemma 7, p. 56 (PDF 56)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_3b.hex_bf.Def_StochOptCoupling_BlackwellPairs

open MeasureTheory ProbabilityTheory Filter Topology

namespace StochOptCoupling

/-- **Lemma 7** (arXiv:2603.11448v1, Lemma 7, p. 56). For a regular set of kernels `Ps` and any
`μ ∈ Δ(X)`, the set `M(μ) = {P ∗ μ : P ∈ Ps}` is a compact convex subset of `Δ(X)`. -/
theorem lemma_7 {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (Ps : Set (Kernel X X)) (hPs : IsRegularKernelSet Ps)
    (μ : ProbabilityMeasure X) :
    IsCompact {ν : ProbabilityMeasure X | InfoLE Ps μ ν} ∧
      MixConvex IsMix {ν : ProbabilityMeasure X | InfoLE Ps μ ν} := by sorry

end StochOptCoupling
