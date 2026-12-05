-- Prove2me | Theorems.hex_d2.hex_2b.Thm_FiniteEnergyPlane_exists_contDiff_mem_convex_eq_comp_of_injOn
-- name    : FiniteEnergyPlane.exists_contDiff_mem_convex_eq_comp_of_injOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:25:27.978498+00:00
-- url     : https://prove2.me/theorems/d22b4a5d-1282-56d0-a87f-e2c39c6a25f3
-- title:
--   Smooth convex-valued extension off an embedded compact set
-- statement:
--   Let $E$, $F$ be finite-dimensional real normed spaces and $G$ a real normed space. Let $U\subseteq F$ be open, $f:F\to E$ smooth on $U$, and $K\subseteq U$ compact such that $f$ is injective on $K$ and $Df(p)$ is bijective for every $p\in K$. Let $\varphi:F\to G$ be smooth on $U$ with $\varphi(U)\subseteq C$ for a convex set $C\subseteq G$, and let $c_0\in C$. Then there is a smooth $g:E\to G$ with $g(E)\subseteq C$ and
--   $$g(f(p))=\varphi(p)\quad\text{for all }p\in K.$$
--
--   Data given along an embedded compact piece of a parametrized submanifold thus extend to globally smooth maps on the ambient space, keeping values in a prescribed convex set (for example positivity, or the upper half-plane).
--
--   **Formalization Note** Smoothness is `ContDiff ℝ ∞` (`ContDiffOn ℝ ∞ … U` for `f` and `φ`); the derivative is `fderiv ℝ f p`.
-- source:
--   Standard differential topology (extension of smooth functions off an embedded compact set; cf. J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., Ch. 2, extension lemma); used for U. Hryniewicz, J. Symplectic Geom. 12 (2014), arXiv:1105.2077, Lemma 3.5

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Extension of convex-valued data off an embedded compact set. Let `E`, `F` be finite-dimensional
real normed spaces and `G` a real normed space. Let `U ⊆ F` be open and `f : F → E` smooth on `U`,
and let `K ⊆ U` be compact with `f` injective on `K` and `Df(p)` bijective for every `p ∈ K`. Let
`φ : F → G` be smooth on `U` with values in a convex set `C` on `U`, and let `c₀ ∈ C`. Then there is a
smooth `g : E → G` with values in `C` everywhere and `g (f p) = φ p` for every `p ∈ K`. -/
theorem exists_contDiff_mem_convex_eq_comp_of_injOn {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (f : F → E) (U : Set F)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (hinj : Set.InjOn f K) (hbij : ∀ p ∈ K, Function.Bijective (fderiv ℝ f p)) (φ : F → G)
    (hφ : ContDiffOn ℝ ∞ φ U) (C : Set G) (hC : Convex ℝ C) (hφC : Set.MapsTo φ U C) (c₀ : G)
    (hc₀ : c₀ ∈ C) :
    ∃ g : E → G, ContDiff ℝ ∞ g ∧ (∀ y, g y ∈ C) ∧ ∀ p ∈ K, g (f p) = φ p := by
  sorry

end FiniteEnergyPlane
