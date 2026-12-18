-- Prove2me | Theorems.hex_a0.hex_e4.Thm_StochOptCoupling_proposition_2
-- name    : StochOptCoupling.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:04.608993+00:00
-- url     : https://prove2.me/theorems/a0e407f9-e789-5616-a539-8a42ab7f02d2
-- title:
--   Proposition 2 (Exposed Points of Multidimensional MPS) — exposed points of MPS(µ) are P^f∗µ for continuous f with strict contact and simplicial-touching regions
-- statement:
--   Let $X=K\subseteq\mathbb R^n$ be full-dimensional, compact and convex, and let $\mu\in\Delta(X)$ be mutually absolutely continuous with respect to Lebesgue measure. The following are equivalent:
--
--   (a) $\nu$ is an exposed point of $\operatorname{MPS}(\mu)$.
--   (b) There are a continuous $f$ and a measurable Markov kernel $P^f$ with the following properties. $f$ has a strict contact. $\nu=P^f*\mu$. $P^f(\cdot\mid x)=\delta_x$ for $x\in S$. For $\mu$-a.e. $x\in S^c$, the affine envelope region $S^c_{h^x}$ is simplicial-touching and $P^f(\cdot\mid x)$ is the unique barycentric splitting of $x$ into the vertices of $R_{h^x}$.
--
--   Here $\bar f$ is the concavification of $f$, $S=\{\bar f=f\}$, and $h^x$ is the supporting hyperplane of $\bar f$ at $x$.
--
--   Differences from the source:
--   - reading: C = "the set of concave functions on ℝⁿ" → the bounded usc functions on X that are concave on X; reason: restricted to X these are the concave functions meeting the standing assumptions of Section 2, whose envelope is the concavification
--   - reading: "for a full-measure set of x ∈ S^c" → for µ-a.e. x with x ∉ S; reason: µ and Lebesgue measure on X have the same null sets; the strict contact's "a.e." is Lebesgue
--   - reading: exp(K): exposed points of K ⊆ Δ(X) → ν ∈ K is the unique maximizer of η ↦ ∫ f dη over K for some continuous f; reason: the paper's usage on p. 15; weak-* continuous linear functionals are integrals of continuous functions
--   - encoding: µ mutually absolutely continuous with respect to Lebesgue measure → µ ≪ lebOn X and lebOn X ≪ µ, lebOn X the comap of Lebesgue measure along X ↪ ℝⁿ; reason: lebOn X is Lebesgue measure restricted to X
--   - encoding: P^f(·|x) is the unique barycentric splitting of x; R_h a simplex with ext(R_h) = T_h → the pushforward of P x to ℝⁿ equals ∑_{v∈V} w_v δ_v with V affinely independent, conv V = R_{h^x}, V = T_{h^x}, w ≥ 0, ∑ w_v = 1, ∑ w_v v = x; reason: the convex hull of an affinely independent V is a simplex with vertex set V, and its barycentric weights are unique
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Proposition 2, p. 19 (PDF 19)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_b3.hex_17.Def_StochOptCoupling_MPSOrbit

open MeasureTheory ProbabilityTheory

namespace StochOptCoupling

/-- **Proposition 2 (Exposed Points of Multidimensional MPS)** (arXiv:2603.11448v1, Proposition 2,
p. 19). Let `X = K ⊆ ℝⁿ` be full-dimensional, compact and convex, and let `μ ∈ Δ(X)` be mutually
absolutely continuous with Lebesgue measure. Then `ν` is an exposed point of `MPS(μ)` iff there is a
continuous `f` with a strict contact and a kernel `P^f` with `ν = P^f ∗ μ`, `P^f(·|x) = δ_x` for
`x ∈ S`, and, for `μ`-a.e. `x ∈ S^c`, the affine envelope region of `x` is simplicial-touching and
`P^f(·|x)` is the unique barycentric splitting of `x`. -/
theorem proposition_2 {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) [CompactSpace K]
    (hKconv : Convex ℝ K) (hKint : (interior K).Nonempty) (μ ν : ProbabilityMeasure K)
    (hμ : (μ : Measure K) ≪ lebOn K) (hleb : lebOn K ≪ (μ : Measure K)) :
    IsExposedPt (MPS K μ) ν ↔
      ∃ f : C(K, ℝ), HasStrictContact K f ∧
        ∃ P : Kernel K K, IsMarkovKernel P ∧ (ν : Measure K) = P ∘ₘ (μ : Measure K) ∧
          (∀ x : K, (x : EuclideanSpace ℝ (Fin n)) ∈ mpsContactSet K f → P x = Measure.dirac x) ∧
          ∀ᵐ (x : K) ∂(μ : Measure K), (x : EuclideanSpace ℝ (Fin n)) ∉ mpsContactSet K f →
            IsSimplicialSplitting K f (x : EuclideanSpace ℝ (Fin n)) ((P x).map Subtype.val) := by sorry

end StochOptCoupling
