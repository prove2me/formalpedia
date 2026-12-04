-- Prove2me | Theorems.hex_82.hex_fa.Thm_FiniteEnergyPlane_eventually_eq_of_hasFDerivAt_of_injective
-- name    : FiniteEnergyPlane.eventually_eq_of_hasFDerivAt_of_injective
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T22:00:49.766281+00:00
-- url     : https://prove2.me/theorems/82fa4da6-4594-5c77-8045-19bf7afaa932
-- title:
--   A map with injective derivative is locally injective at the base point along filters
-- statement:
--   Let $E$ be a finite-dimensional real normed space, $F$ a real normed space, and $f:E\to F$ differentiable at $x$ with injective derivative $f'$. If $p:\alpha\to E$ tends to $x$ along a filter $l$ and eventually $f(p(a))=f(x)$, then eventually $p(a)=x$.
--
--   A reusable local-uniqueness fact for maps whose derivative is injective at a single point.
--
--   **Formalization Note** Differentiability is `HasFDerivAt f f' x` with `f' : E →L[ℝ] F`; injectivity is `Function.Injective f'`; "eventually" is `∀ᶠ a in l`.
-- source:
--   Standard differential calculus; used for U. Hryniewicz, J. Symplectic Geom. 12 (2014), arXiv:1105.2077, Lemma 3.5

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace FiniteEnergyPlane

open Filter Topology

/-- A map with injective derivative at `x` on a finite-dimensional real normed space takes the value
`f x` near `x` only at `x`, along any filter: if `p → x` along `l` and eventually `f (p a) = f x`,
then eventually `p a = x`. -/
theorem eventually_eq_of_hasFDerivAt_of_injective {α E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f f' x)
    (hinj : Function.Injective f') {l : Filter α} {p : α → E} (hp : Tendsto p l (𝓝 x))
    (heq : ∀ᶠ a in l, f (p a) = f x) : ∀ᶠ a in l, p a = x := by
  sorry

end FiniteEnergyPlane
