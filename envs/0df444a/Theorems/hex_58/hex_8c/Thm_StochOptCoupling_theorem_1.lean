-- Prove2me | Theorems.hex_58.hex_8c.Thm_StochOptCoupling_theorem_1
-- name    : StochOptCoupling.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:18.963134+00:00
-- url     : https://prove2.me/theorems/588cd690-cfcb-54e8-bb8f-01e52c46b820
-- title:
--   Theorem 1 (Equivalence Theorem) — min-closure ⇔ affine value functions ⇔ order-preserving couplings ⇔ trapezoid graph property
-- statement:
--   Let $X$ be a compact Polish space and $C$ a convex cone of bounded upper semicontinuous functions on $X$ satisfying the standing assumptions (i)-(iv) of Section 2. The following are equivalent:
--
--   (a) $C$ is min-closed.
--   (b) For every bounded upper semicontinuous $f$, the value function $V^\star_f$ is affine on $\Delta(X)$.
--   (c) $\preceq_C$ admits order-preserving couplings: for every $\nu\preceq_C\mu$ there is a measurable Markov kernel $P$ with $\nu=P*\mu$ and $P*\delta_x\preceq_C\delta_x$ for every $x$.
--   (d) For every bounded upper semicontinuous $f$, $X^\star_f$ has the trapezoid graph property. That is, for every closed convex $M\subseteq\Delta(X)$ the graph $G^M_f$ is convex and $\operatorname{ext}(G^M_f)=\{(\mu,\nu):\mu\in\operatorname{ext}(M),\ \nu\in\operatorname{ext}(X^\star_f(\mu))\}$.
--
--   Differences from the source:
--   - encoding: Δ(X) with the weak-* topology; measurable Markov kernels P, P∗µ and P∗δ_x → ProbabilityMeasure X with Mathlib's topology of weak convergence; ProbabilityTheory.Kernel X X with IsMarkovKernel, P ∘ₘ µ and P x; reason: on a compact Polish space these are the same objects (P∗δ_x = P(·|x))
--   - encoding: C a convex cone of bounded usc functions with (i)-(iv) of Section 2 (p. 11, footnotes 6-7) → IsTestCone C; (iv) asks the pointwise limit of the decreasing sequence to be a bounded function; reason: for a decreasing sequence from a bounded member, a bounded limit is the same as a uniform bound
--   - reading: f in the optimization problems ("for all f") → every bounded upper semicontinuous f : X → ℝ; reason: Section 2 (p. 12) fixes the objective as a bounded usc f
--   - encoding: V⋆_f(µ) = max over ν ⪯_C µ of ∫ f dν → valueFn C f µ = sSup of the values ∫ f dν over the orbit; reason: the set is nonempty (µ ⪯_C µ) and bounded for bounded f; the maximum is attained (Lemma 3), so max = sup
--   - reading: affine maps, convex sets and extreme points of subsets of Δ(X) (and of Δ(X)×Δ(X), Δ(X)^n) → defined through the mixture relation ρ = t µ + (1 − t) ν on the underlying measures (componentwise, with a common weight, for pairs and families); reason: Δ(X) is a convex subset of the space of signed measures, not a vector space; these are the usual notions in that space
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Theorem 1, p. 13 (PDF 13)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_68.hex_62.Def_StochOptCoupling_StochOpt

open MeasureTheory ProbabilityTheory Filter Topology

namespace StochOptCoupling

/-- **Theorem 1 (Equivalence Theorem)** (Yang and Yang, *Stochastic Optimization and Coupling*,
arXiv:2603.11448v1, Theorem 1, p. 13). Let `X` be a compact Polish space and `C` a convex cone of
bounded upper semicontinuous functions satisfying the standing assumptions (i)-(iv) of Section 2. The
following are equivalent: (a) `C` is min-closed; (b) `V⋆_f` is affine on `Δ(X)` for every bounded upper
semicontinuous `f`; (c) `⪯_C` admits order-preserving couplings; (d) `X⋆_f` has the trapezoid graph
property for every bounded upper semicontinuous `f`. -/
theorem theorem_1 {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (C : Set (X → ℝ)) (hC : IsTestCone C) :
    List.TFAE
      [MinClosed C,
       ∀ f : X → ℝ, IsBddUSC f → IsMixAffine (valueFn C f),
       AdmitsOrderPreservingCouplings C,
       ∀ f : X → ℝ, IsBddUSC f → HasTrapezoidGraph C f] := by sorry

end StochOptCoupling
