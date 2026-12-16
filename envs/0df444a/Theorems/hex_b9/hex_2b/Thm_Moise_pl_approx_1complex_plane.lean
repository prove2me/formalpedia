-- Prove2me | Theorems.hex_b9.hex_2b.Thm_Moise_pl_approx_1complex_plane
-- name    : Moise.pl_approx_1complex_plane
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T20:56:25.53169+00:00
-- url     : https://prove2.me/theorems/b92b66a4-0330-53b1-aa4e-3512a53406ee
-- title:
--   PL approximation of embeddings of 1-complexes in $\mathbb{R}^2$
-- statement:
--   Let $K_1$ be a $1$-dimensional Euclidean complex, $h : |K_1| \to \mathbb{R}^2$ a topological embedding, and $\varepsilon > 0$. Then there exist a Euclidean complex $K_2$ in $\mathbb{R}^2$ and a PL homeomorphism $f : |K_1| \to |K_2|$ within $\varepsilon$ of $h$ that agrees with $h$ on every vertex of $K_1$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 6, Theorem 2, pp. 46–48.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex

namespace Moise

theorem pl_approx_1complex_plane {m : ℕ}
    (K₁ : EuclideanComplex m) (hdim : ∀ σ ∈ K₁.simplices, σ.dim ≤ 1)
    (h : K₁.polyhedron → EuclideanSpace ℝ (Fin 2)) (hh : Topology.IsEmbedding h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K₂ : EuclideanComplex 2) (f : K₁.polyhedron ≃ₜ K₂.polyhedron),
      IsPLHomeomorph K₁ K₂ f ∧
      (∀ x : K₁.polyhedron, dist (f x).1 (h x) < ε) ∧
      (∀ v ∈ K₁.vertices, ∀ hv : v ∈ K₁.polyhedron, (f ⟨v, hv⟩).1 = h ⟨v, hv⟩) := by sorry

end Moise
