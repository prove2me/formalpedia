-- Prove2me | Theorems.hex_b7.hex_4c.Thm_NatInvMeasMWU_theorem_4_2
-- name    : NatInvMeasMWU.theorem_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:44.217143+00:00
-- url     : https://prove2.me/theorems/b74c2051-21ae-5cc8-83f7-9e1a53c837da
-- title:
--   Theorem 4.2 — affine, convex and concave observables against an invariant measure whose a.e. Cesàro averages converge to a fixed point
-- statement:
--   Let $X$ be a compact convex subset of a real topological vector space $E$, $f:X\to X$ continuous, $\mu$ an $f$-invariant Borel probability measure on $X$, and $p$ a fixed point of $f$ (in the paper, the unique interior fixed point; interiority and uniqueness are not assumed). Assume that for $\mu$-almost every $x$ the time-average trajectory $\frac1m\sum_{k=0}^{m-1}f^k(x)$ converges to $p$ in $E$. Then for every $O$ continuous on $X$: (1) if $O$ is affine on $X$ (convex and concave), $\int O\,d\mu=O(p)$; (2) if $O$ is convex on $X$, $\int O\,d\mu\ge O(p)$; (3) if $O$ is concave on $X$, $\int O\,d\mu\le O(p)$.
--
--   Differences from the source:
--   - generalization: X a nonempty compact metric space (Assumption 1, Section 2) that is a convex subset of a linear space → X a compact convex subset of an arbitrary real topological vector space E with the subspace topology, not assumed metrizable, and the Cesàro averages converging in E; reason: the statement and the proof use only compactness, continuity, convexity and the ergodic theorem; every compact convex subset of ℝ^d or of a metrizable topological vector space is an instance
--   - reading: O linear/affine → O convex and concave on X (affine along every segment of X) and continuous on X; reason: on a convex set these are the affine observables; the restriction of a continuous affine map of E is an instance
--   - reading: "almost everywhere", with footnote 2: the only measure of Section 4 → μ-almost every x (∀ᵐ x ∂μ); reason: footnote 2, p. 4 (PDF 5)
--   - generalization: p a unique interior fixed point of f → p any fixed point of f (no interiority, no uniqueness); reason: "interior" is ambiguous in the source (topological interior in the ambient space, which is empty for every compact convex set of an infinite-dimensional Hausdorff space, or relative interior); neither condition is used, since by invariance ∫ O dμ = ∫ Ô_m dμ for every m and Ô_m(x) ≥ O((1/m)Σ f^k x) → O(p) by Jensen, so bounded convergence (Fatou in the convex case) gives the conclusions; every reading of the source hypothesis is an instance
--   - encoding: invariance μ(f⁻¹A) = μ(A) for every Borel A → Mathlib MeasurePreserving f μ μ (f measurable and map f μ = μ); reason: f is continuous, hence Borel measurable, so the measurability clause excludes nothing
--   - encoding: O : X → ℝ → O : E → ℝ with continuity, convexity and concavity required only on X; reason: every function on X extends to E, and the statement only evaluates O on X
-- source:
--   arXiv:2607.21805v1, Theorem 4.2, p. 5 (PDF 6)

import Mathlib

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace NatInvMeasMWU

/-- **Theorem 4.2** (arXiv:2607.21805v1, p. 5 (PDF 6)). Let `X` be a compact convex subset of a
real topological vector space `E` (with its Borel σ-algebra), `f : X → X` continuous, `μ` an
`f`-invariant Borel probability measure on `X`, and `p` a fixed point of `f` (the paper's `p` is
the unique interior fixed point; interiority and uniqueness are not needed and are not assumed, so
every reading of "interior" is an instance). Assume that for `μ`-almost every `x` the time-average trajectory
`(1/m) ∑_{k=0}^{m-1} f^k(x)` converges to `p` (equation (3)). Then for every observable `O`
continuous on `X`:
1. if `O` is affine on `X` (convex and concave on `X`), then `∫ O dμ = O(p)`;
2. if `O` is convex on `X`, then `∫ O dμ ≥ O(p)`;
3. if `O` is concave on `X`, then `∫ O dμ ≤ O(p)`. -/
theorem theorem_4_2 {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : Set E} (hXc : IsCompact X) (hXconv : Convex ℝ X)
    (f : X → X) (hf : Continuous f) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving f μ μ) (p : X) (hp_fix : f p = p)
    (havg : ∀ᵐ x ∂μ, Tendsto
      (fun m : ℕ => (m : ℝ)⁻¹ • ∑ k ∈ Finset.range m, ((f^[k] x : X) : E)) atTop (𝓝 (p : E))) :
    (∀ O : E → ℝ, ContinuousOn O X → ConvexOn ℝ X O → ConcaveOn ℝ X O →
        ∫ x, O x ∂μ = O p) ∧
    (∀ O : E → ℝ, ContinuousOn O X → ConvexOn ℝ X O → O p ≤ ∫ x, O x ∂μ) ∧
    (∀ O : E → ℝ, ContinuousOn O X → ConcaveOn ℝ X O → ∫ x, O x ∂μ ≤ O p) := by sorry

end NatInvMeasMWU
