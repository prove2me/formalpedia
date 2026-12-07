-- Prove2me | Theorems.hex_63.hex_ce.Thm_FiniteEnergyPlane_exists_injOn_prod_Ioo_of_injective_fderivWithin
-- name    : FiniteEnergyPlane.exists_injOn_prod_Ioo_of_injective_fderivWithin
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T12:50:28.804489+00:00
-- url     : https://prove2.me/theorems/63cee3f0-1257-539b-b74b-9e0a71cd7319
-- title:
--   An embedding that is the slice of a family immersive along it stays an embedding of a thin product
-- statement:
--   Let $X$ be a finite-dimensional real normed space, $E$ a real normed space, and $K\subset X$ a compact convex set of unique differentiability (for instance a closed ball). Let $\varepsilon_0>0$ and let $\Phi:\mathbb{R}\times X\to E$ be of class $C^1$ on $(-\varepsilon_0,\varepsilon_0)\times K$ such that
--   * the slice $x\mapsto\Phi(0,x)$ is injective on $K$;
--   * the derivative $D\Phi(0,x)$, taken within $(-\varepsilon_0,\varepsilon_0)\times K$, is injective for every $x\in K$.
--
--   Then there is $\varepsilon$ with $0<\varepsilon\le\varepsilon_0$ such that
--   $$\Phi\ \text{is injective on }(-\varepsilon,\varepsilon)\times K\quad\text{and}\quad D\Phi(p)\ \text{is injective for every } p\in(-\varepsilon,\varepsilon)\times K,$$
--   the derivative now taken within $(-\varepsilon,\varepsilon)\times K$.
--
--   Role: an embedding of $K$ that is the time-zero slice of a one-parameter family, with the family immersive along $\{0\}\times K$, stays an embedding of a thin product $(-\varepsilon,\varepsilon)\times K$; this is the form needed for families of embedded disks.
--
--   **Formalization Note** The derivatives are `fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ K)`, the hypothesis on $K$ is `IsCompact K`, `Convex ℝ K` and `UniqueDiffOn ℝ K`, and $C^1$ is `ContDiffOn ℝ 1`.
-- source:
--   Standard (cf. the stability of embeddings of compact manifolds, e.g. M. W. Hirsch, Differential Topology, Springer 1976, Ch. 2)

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Set Topology

/-- Stability of an embedding in a one-parameter family. Let `K` be a compact convex set of unique
differentiability in a finite-dimensional real normed space and `Φ` a `C¹` map on `(-ε₀, ε₀) × K` whose
slice `x ↦ Φ (0, x)` is injective on `K` and whose derivative (within `(-ε₀, ε₀) × K`) is injective at every
point of `{0} × K`. Then for some `ε ∈ (0, ε₀]` the map `Φ` is injective on `(-ε, ε) × K` with injective
derivative (within `(-ε, ε) × K`) at every point. -/
theorem exists_injOn_prod_Ioo_of_injective_fderivWithin {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set X) (hK : IsCompact K) (hKc : Convex ℝ K) (hKu : UniqueDiffOn ℝ K) (ε₀ : ℝ)
    (hε₀ : 0 < ε₀) (Φ : ℝ × X → E) (hΦ : ContDiffOn ℝ 1 Φ (Ioo (-ε₀) ε₀ ×ˢ K))
    (hinj : InjOn (fun x => Φ (0, x)) K)
    (hd : ∀ x ∈ K, Function.Injective (fderivWithin ℝ Φ (Ioo (-ε₀) ε₀ ×ˢ K) (0, x))) :
    ∃ ε > 0, ε ≤ ε₀ ∧ InjOn Φ (Ioo (-ε) ε ×ˢ K) ∧
      ∀ p ∈ Ioo (-ε) ε ×ˢ K, Function.Injective (fderivWithin ℝ Φ (Ioo (-ε) ε ×ˢ K) p) := by
  sorry

end FiniteEnergyPlane
