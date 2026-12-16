-- Prove2me | Theorems.hex_4c.hex_7a.Thm_Moise_pl_approx_open_2manifold
-- name    : Moise.pl_approx_open_2manifold
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T20:57:14.741719+00:00
-- url     : https://prove2.me/theorems/4c7ac1cf-f8bb-583f-81b7-359ca3e634af
-- title:
--   PL approximation on open subsets of triangulated 2-manifolds
-- statement:
--   Let $K_1, K_2$ be triangulated $2$-manifolds, $U \subseteq |K_1|$ open, $h : U \to |K_2|$ an open embedding, $C \subseteq U$ compact, and $\varepsilon > 0$. Then there exist finite complexes $L_1, L_2$ with $C \subseteq |L_1| \subseteq U$, $|L_2| \subseteq |K_2|$, and a PL homeomorphism $f : |L_1| \to |L_2|$ within $\varepsilon$ of $h$ on $C$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 8, Theorem 4, pp. 63–64.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra

namespace Moise

theorem pl_approx_open_2manifold {n m : ℕ}
    (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (h₁ : IsTriangulatedManifold 2 K₁) (h₂ : IsTriangulatedManifold 2 K₂)
    (U : Set K₁.polyhedron) (hU : IsOpen U)
    (h : U → K₂.polyhedron) (hh : Topology.IsOpenEmbedding h)
    (C : Set K₁.polyhedron) (hC_compact : IsCompact C) (hCU : C ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (L₁ : EuclideanComplex n) (L₂ : EuclideanComplex m)
      (hL₁U : L₁.polyhedron ⊆ Subtype.val '' U)
      (hL₂K₂ : L₂.polyhedron ⊆ K₂.polyhedron),
      L₁.IsFinite ∧ L₂.IsFinite ∧
      Subtype.val '' C ⊆ L₁.polyhedron ∧
      ∃ f : L₁.polyhedron ≃ₜ L₂.polyhedron,
        IsPLHomeomorph L₁ L₂ f ∧
        ∀ x : K₁.polyhedron, ∀ hxC : x ∈ C, ∀ hxL₁ : x.1 ∈ L₁.polyhedron,
          dist (f ⟨x.1, hxL₁⟩).1 (h ⟨x, hCU hxC⟩).1 < ε := by sorry

end Moise
