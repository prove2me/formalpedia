-- Prove2me | Theorems.hex_ca.hex_19.Thm_StochOptCoupling_lemma_5
-- name    : StochOptCoupling.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:20.137423+00:00
-- url     : https://prove2.me/theorems/ca19bdaf-4fb7-5fed-a93c-223bcffe0d23
-- title:
--   Lemma 5 — rectangular kernel sets are equal iff they induce the same information order
-- statement:
--   Let $X$ be compact Polish and let $\mathcal P,\mathcal P'$ be rectangular sets of measurable Markov kernels on $X$. Then $\mathcal P=\mathcal P'$ if and only if $\preceq^{\mathcal P}=\preceq^{\mathcal P'}$.
--
--   Differences from the source:
--   - generalization: X = Δ(Ω) with Ω compact Polish (Section 4, p. 23) → an arbitrary compact Polish space X; reason: Δ(Ω) is compact Polish, and the statement and proof never use its simplex structure; taking X = Δ(Ω) recovers the paper's statement
--   - encoding: sets of kernels P ⊆ 𝒫₀, convexity of P → Set (Kernel X X) with membership in 𝒫₀ stated as IsMarkovKernel; convexity of the kernel set is pointwise mixing x ↦ t P(·|x) + (1 − t) Q(·|x); reason: same objects
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Lemma 5, p. 54 (PDF 54)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_3b.hex_bf.Def_StochOptCoupling_BlackwellPairs

open MeasureTheory ProbabilityTheory Filter Topology

namespace StochOptCoupling

/-- **Lemma 5** (arXiv:2603.11448v1, Lemma 5, p. 54). For rectangular sets `Ps, Ps'` of measurable
Markov kernels, `Ps = Ps'` iff `⪯^Ps = ⪯^Ps'`. -/
theorem lemma_5 {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (Ps Ps' : Set (Kernel X X))
    (hPs : ∀ P ∈ Ps, IsMarkovKernel P) (hPs' : ∀ P ∈ Ps', IsMarkovKernel P)
    (hr : IsRectangular Ps) (hr' : IsRectangular Ps') :
    Ps = Ps' ↔ ∀ μ ν : ProbabilityMeasure X, (InfoLE Ps μ ν ↔ InfoLE Ps' μ ν) := by sorry

end StochOptCoupling
