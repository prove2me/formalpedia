-- Prove2me | Theorems.hex_d2.hex_c7.Thm_GrossWilsonK3_thm_6_4
-- name    : GrossWilsonK3.thm_6_4
-- status  : Open
-- author  : @sideart314
-- created : 2026-11-29T15:30:43.863133+00:00
-- url     : https://prove2.me/theorems/d2c7c6ab-d466-5460-b8b2-d8f0f9569e6e
-- title:
--   Theorem 6.4: K3 surfaces converge to $\mathbb{P}^1$ with McLean's metric
-- statement:
--   Let $j : J \to \mathbb{P}^1$ be an elliptically fibred K3 surface with a holomorphic section whose singular fibres are all of Kodaira type $I_1$. Let $\Omega_0$ be its holomorphic 2-form and $\Delta$ its discriminant locus. Let $f_i : X_i \to \mathbb{P}^1$ be a sequence of elliptically fibred K3 surfaces with Jacobian $j$, that is, $J$ with holomorphic 2-forms
--   $$ \Omega_i = \Omega_0 + j^*\alpha_i $$
--   for smooth 2-forms $\alpha_i$ on $\mathbb{P}^1$ and the corresponding complex structures. Let $\omega_i$ be Ricci-flat Kähler forms on $X_i$ with $\omega_i^2 = (\mathrm{Re}\,\Omega_i)^2$, so that $\int \omega_i^2$ is independent of $i$. Suppose the fibre areas satisfy
--   $$ \int_{f_i^{-1}(b)} \omega_i = \epsilon_i \to 0 . $$
--   Then the Riemannian manifolds $(X_i, \epsilon_i\,\omega_i)$ converge in the Gromov–Hausdorff sense to $\mathbb{P}^1$, with the distance induced by the singular Riemannian metric
--   $$ W_0^{-1}\, dy \otimes d\bar y $$
--   (McLean's metric). Here $W_0^{-1} = \mathrm{Im}(\bar\tau_1\tau_2)$ for periods $\tau_1, \tau_2$ of the fibres in canonical coordinates.
--
--   This is the metric form of the Strominger–Yau–Zaslow picture for K3 surfaces: as the fibres shrink, they collapse to points and the limit is the 2-sphere with McLean's metric, singular at 24 points.
--
--   **Formalization Note** "Jacobian $j$" is encoded as in Section 1 of the paper: the same smooth manifold, with $\Omega_i = \Omega_0 + j^*\alpha_i$. "Ricci-flat with $\omega_i^2$ independent of $i$" is encoded by the paper's normalisation $\omega_i\wedge\omega_i = \mathrm{Re}\,\Omega_i\wedge\mathrm{Re}\,\Omega_i$ pointwise, which on a compact surface with a holomorphic volume form is equivalent to Ricci-flatness with fixed volume. The fibre-area hypothesis is imposed for $b \notin \Delta$; the value is the same for every fibre. The rescaled metric $\epsilon_i\omega_i$ has distance $\sqrt{\epsilon_i}\,d_{\omega_i}$.
-- source:
--   M. Gross and P.M.H. Wilson, Large complex structure limits of K3 surfaces, J. Differential Geom. 55 (2000), 475-546, arXiv:math/0008018 (v3, April 2001), https://arxiv.org/abs/math/0008018; §6, Theorem 6.4 (p. 60)

import Mathlib
import Definitions.hex_f8.hex_7d.Def_GrossWilsonK3_Geometry
import Definitions.hex_c4.hex_00.Def_GrossWilsonK3_Distances
import Definitions.hex_31.hex_4e.Def_GrossWilsonK3_GromovHausdorff

open scoped Manifold ContDiff
open Filter Topology

namespace GrossWilsonK3

theorem thm_6_4
    {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold I4 ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M]
    (J₀ : EndField M) (Ω₀ : ComplexTwoForm M) (j : M → OnePoint ℂ) (σ₀ : OnePoint ℂ → M)
    (hK3 : IsK3 J₀ Ω₀) (hfib : IsEllipticFibration J₀ j) (hI1 : AllSingularFibresI1 j)
    (hσ₀ : IsHolomorphicSection J₀ j σ₀)
    (α : ℕ → BaseTwoForm) (Ω : ℕ → ComplexTwoForm M) (J : ℕ → EndField M)
    (κ : ℕ → RealTwoForm M) (ε : ℕ → ℝ)
    (hΩ : ∀ i x u v, Ω i x ![u, v] = Ω₀ x ![u, v] + pullbackBase j (α i) x u v)
    (hJ : ∀ i, IsAlmostComplex (J i)) (hΩJ : ∀ i, IsType20 (J i) (Ω i))
    (hκ : ∀ i, IsKahlerForm (J i) (κ i))
    (hRicciFlat : ∀ i x v, wedge22 (κ i x) (κ i x) v = wedge22 (rePart (Ω i) x) (rePart (Ω i) x) v)
    (harea : ∀ i b, b ∉ criticalValues j → fibreArea J₀ j (κ i) b = ε i)
    (hε : Tendsto ε atTop (𝓝 0)) :
    GHConverges (fun i x y => Real.sqrt (ε i) * riemDist (kahlerMetric (κ i) (J i)) x y)
      (mcLeanDist J₀ Ω₀ j) := by
  sorry

end GrossWilsonK3
