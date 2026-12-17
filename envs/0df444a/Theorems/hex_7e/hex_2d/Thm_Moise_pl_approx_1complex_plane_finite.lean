-- Prove2me | Theorems.hex_7e.hex_2d.Thm_Moise_pl_approx_1complex_plane_finite
-- name    : Moise.pl_approx_1complex_plane_finite
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-17T00:53:13.947157+00:00
-- url     : https://prove2.me/theorems/7e2d37f3-92f3-5e91-b007-57bcf2f32dd7
-- title:
--   PL approximation of embeddings of finite 1-complexes in $\mathbb{R}^2$
-- statement:
--   Let $K_1$ be a finite $1$-dimensional Euclidean complex, $h : |K_1| \to \mathbb{R}^2$ a topological embedding, and $\varepsilon > 0$. Then there exist a Euclidean complex $K_2$ in $\mathbb{R}^2$ and a PL homeomorphism $f : |K_1| \to |K_2|$ such that
--
--   $$\|f(x) - h(x)\| < \varepsilon \quad \text{for all } x \in |K_1|,$$
--
--   and $f(v) = h(v)$ for every vertex $v$ of $K_1$.
--
--   This is the approximation step used for planar homeomorphisms in Chapter 6 of Moise. Compared with the earlier milestone `Moise.pl_approx_1complex_plane`, the hypothesis that $K_1$ is finite is added: a Euclidean complex in $\mathbb{R}^2$ has a closed polyhedron, so an infinite complex embedded onto a bounded non-closed set, such as the real line embedded onto an open segment, admits no such $K_2$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 6, Theorem 2, pp. 46–48.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex

namespace Moise

theorem pl_approx_1complex_plane_finite {m : ℕ}
    (K₁ : EuclideanComplex m) (hfin : K₁.IsFinite) (hdim : ∀ σ ∈ K₁.simplices, σ.dim ≤ 1)
    (h : K₁.polyhedron → EuclideanSpace ℝ (Fin 2)) (hh : Topology.IsEmbedding h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K₂ : EuclideanComplex 2) (f : K₁.polyhedron ≃ₜ K₂.polyhedron),
      IsPLHomeomorph K₁ K₂ f ∧
      (∀ x : K₁.polyhedron, dist (f x).1 (h x) < ε) ∧
      (∀ v ∈ K₁.vertices, ∀ hv : v ∈ K₁.polyhedron, (f ⟨v, hv⟩).1 = h ⟨v, hv⟩) := by sorry

end Moise
