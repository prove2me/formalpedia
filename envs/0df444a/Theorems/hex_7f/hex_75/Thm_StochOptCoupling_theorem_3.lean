-- Prove2me | Theorems.hex_7f.hex_75.Thm_StochOptCoupling_theorem_3
-- name    : StochOptCoupling.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:20.795329+00:00
-- url     : https://prove2.me/theorems/7f75f2ca-c6d4-582e-a3dc-d9a30b55fcf2
-- title:
--   Theorem 3 (Blackwell-Consistent Pairs) — consistency ⇔ invariance ⇔ one-shot sufficiency ⇔ composition-closure ⇔ max-closure, and uniqueness of the consistent pair
-- statement:
--   Let $X$ be a compact Polish space. For every regular pair $(C,\mathcal P)$ the following are equivalent:
--
--   (a) $(C,\mathcal P)$ is Blackwell-consistent, i.e. $\preceq_C=\preceq^{\mathcal P}$.
--   (b) $(C,\mathcal P)$ is Blackwell-invariant: $\Psi(C)=\mathcal P$ and $\Phi(\mathcal P)=C$.
--   (c) $\mathcal P$ is one-shot sufficient and $C=\Phi(\mathcal P)$.
--   (d) $\mathcal P$ is composition-closed and $C=\Phi(\mathcal P)$.
--   (e) $C$ is max-closed and $\mathcal P=\Psi(C)$.
--
--   Moreover, every Blackwell-consistent order $\preceq$ on $\Delta(X)$ has exactly one consistent pair, that is, exactly one regular pair $(C,\mathcal P)$ with $\preceq_C=\preceq=\preceq^{\mathcal P}$.
--
--   Differences from the source:
--   - generalization: X = Δ(Ω) with Ω compact Polish (Section 4, p. 23) → an arbitrary compact Polish space X; reason: Δ(Ω) is compact Polish, and the statement and proof never use its simplex structure; taking X = Δ(Ω) recovers the paper's statement
--   - encoding: Δ(X) with the weak-* topology; measurable Markov kernels P, P∗µ and P∗δ_x → ProbabilityMeasure X with Mathlib's topology of weak convergence; ProbabilityTheory.Kernel X X with IsMarkovKernel, P ∘ₘ µ and P x; reason: on a compact Polish space these are the same objects (P∗δ_x = P(·|x))
--   - encoding: sets of kernels P ⊆ 𝒫₀, convexity of P → Set (Kernel X X) with membership in 𝒫₀ stated as IsMarkovKernel; convexity of the kernel set is pointwise mixing x ↦ t P(·|x) + (1 − t) Q(·|x); reason: same objects
--   - reading: one-shot sufficiency "for all f and all x" → for every bounded upper semicontinuous f and every x; reason: the objective class of Section 2; the proof of (c) ⇒ (d) uses continuous f only, and composition-closure gives the identity for every f
--   - reading: every Blackwell-consistent order admits a unique consistent pair → ∃! (C, P) with IsConsistentPairFor R C P (regular, ⪯_C = R = ⪯^P); reason: consistent pairs are regular by definition (p. 24)
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Theorem 3, p. 26 (PDF 26)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_3b.hex_bf.Def_StochOptCoupling_BlackwellPairs

open MeasureTheory ProbabilityTheory Filter Topology

namespace StochOptCoupling

/-- **Theorem 3 (Blackwell-Consistent Pairs)** (arXiv:2603.11448v1, Theorem 3, pp. 26-27). For every
regular pair `(C, Ps)` the following are equivalent: (a) `(C, Ps)` is Blackwell-consistent
(`⪯_C = ⪯^Ps`); (b) `(C, Ps)` is Blackwell-invariant; (c) `Ps` is one-shot sufficient and `C = Φ(Ps)`;
(d) `Ps` is composition-closed and `C = Φ(Ps)`; (e) `C` is max-closed and `Ps = Ψ(C)`. Moreover, every
Blackwell-consistent order admits a unique consistent pair. -/
theorem theorem_3 {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    (∀ (C : Set (X → ℝ)) (Ps : Set (Kernel X X)), IsRegularPair C Ps →
      List.TFAE
        [IsBlackwellConsistentPair C Ps,
         BlackwellInvariant C Ps,
         OneShotSufficient Ps ∧ C = Phi Ps,
         CompositionClosed Ps ∧ C = Phi Ps,
         MaxClosed C ∧ Ps = Psi C]) ∧
    ∀ R : ProbabilityMeasure X → ProbabilityMeasure X → Prop, IsBlackwellConsistent R →
      ∃! CP : Set (X → ℝ) × Set (Kernel X X), IsConsistentPairFor R CP.1 CP.2 := by sorry

end StochOptCoupling
