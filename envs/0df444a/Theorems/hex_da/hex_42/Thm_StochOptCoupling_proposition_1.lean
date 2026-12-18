-- Prove2me | Theorems.hex_da.hex_42.Thm_StochOptCoupling_proposition_1
-- name    : StochOptCoupling.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:36.615713+00:00
-- url     : https://prove2.me/theorems/da42f1ec-a9d9-552c-bb78-aec134be78eb
-- title:
--   Proposition 1 (Extreme and Exposed Points of Stochastic Orbits) — under min-closure, uniquely rationalized by a pointwise extreme (commonly exposed) kernel
-- statement:
--   Let $X$ be compact Polish, $C$ a min-closed cone satisfying the standing assumptions of Section 2, $\mu\in\Delta(X)$ and $K_\mu=\{\nu:\nu\preceq_C\mu\}$.
--
--   (i) $\nu\in\operatorname{ext}(K_\mu)$ iff $(\mu,\nu)$ is uniquely rationalized by an order-preserving kernel $P$ such that $P*\delta_x$ is an extreme point of $K_{\delta_x}$ for $\mu$-a.e. $x$.
--   (ii) $\nu\in\operatorname{exp}(K_\mu)$ iff $(\mu,\nu)$ is uniquely rationalized by an order-preserving kernel $P$ such that, for a single continuous $f$, $P*\delta_x$ is exposed in $K_{\delta_x}$ by $f$ for $\mu$-a.e. $x$.
--
--   Here $P$ is order-preserving for $(\mu,\nu)$ if $\nu=P*\mu$ and $P*\delta_x\preceq_C\delta_x$ for $\mu$-a.e. $x$. The pair is uniquely rationalized by $P$ if, in addition, every order-preserving kernel for $(\mu,\nu)$ agrees with $P$ $\mu$-a.e.
--
--   Differences from the source:
--   - encoding: Δ(X) with the weak-* topology; measurable Markov kernels P, P∗µ and P∗δ_x → ProbabilityMeasure X with Mathlib's topology of weak convergence; ProbabilityTheory.Kernel X X with IsMarkovKernel, P ∘ₘ µ and P x; reason: on a compact Polish space these are the same objects (P∗δ_x = P(·|x))
--   - encoding: C a convex cone of bounded usc functions with (i)-(iv) of Section 2 (p. 11, footnotes 6-7) → IsTestCone C; (iv) asks the pointwise limit of the decreasing sequence to be a bounded function; reason: for a decreasing sequence from a bounded member, a bounded limit is the same as a uniform bound
--   - reading: affine maps, convex sets and extreme points of subsets of Δ(X) (and of Δ(X)×Δ(X), Δ(X)^n) → defined through the mixture relation ρ = t µ + (1 − t) ν on the underlying measures (componentwise, with a common weight, for pairs and families); reason: Δ(X) is a convex subset of the space of signed measures, not a vector space; these are the usual notions in that space
--   - reading: exp(K): exposed points of K ⊆ Δ(X) → ν ∈ K is the unique maximizer of η ↦ ∫ f dη over K for some continuous f; reason: the paper's usage on p. 15; weak-* continuous linear functionals are integrals of continuous functions
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Proposition 1, p. 18 (PDF 18)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_68.hex_62.Def_StochOptCoupling_StochOpt

open MeasureTheory ProbabilityTheory Filter Topology

namespace StochOptCoupling

/-- **Proposition 1 (Extreme and Exposed Points of Stochastic Orbits)** (arXiv:2603.11448v1,
Proposition 1, p. 18). Let `C` be min-closed and `K_μ = {ν : ν ⪯_C μ}`.
(i) `ν ∈ ext(K_μ)` iff `(μ, ν)` is uniquely rationalized by an order-preserving kernel `P` with
`P ∗ δ_x ∈ ext(K_{δ_x})` for `μ`-a.e. `x`.
(ii) `ν ∈ exp(K_μ)` iff `(μ, ν)` is uniquely rationalized by an order-preserving kernel `P` such that,
for one continuous `f`, `P ∗ δ_x` is exposed in `K_{δ_x}` by `f` for `μ`-a.e. `x`. -/
theorem proposition_1 {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (C : Set (X → ℝ)) (hC : IsTestCone C)
    (hmin : MinClosed C) (μ ν : ProbabilityMeasure X) :
    (MixExtreme IsMix (orbit C μ) ν ↔
      ∃ P : Kernel X X, UniquelyRationalizedBy C μ ν P ∧
        ∀ᵐ x ∂(μ : Measure X), ∃ η : ProbabilityMeasure X, (η : Measure X) = P x ∧
          MixExtreme IsMix (orbit C (diracPM x)) η) ∧
    (IsExposedPt (orbit C μ) ν ↔
      ∃ P : Kernel X X, UniquelyRationalizedBy C μ ν P ∧ ∃ f : C(X, ℝ),
        ∀ᵐ x ∂(μ : Measure X), ∃ η : ProbabilityMeasure X, (η : Measure X) = P x ∧
          ExposedBy (orbit C (diracPM x)) f η) := by sorry

end StochOptCoupling
