-- Prove2me | Theorems.hex_84.hex_af.Thm_Moise_pl_approx_homeomorph_open_plane
-- name    : Moise.pl_approx_homeomorph_open_plane
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T18:45:05.189704+00:00
-- url     : https://prove2.me/theorems/84af4568-321f-5715-b308-292bd4a3b38a
-- title:
--   PL approximation of homeomorphisms between open subsets of $\mathbb{R}^2$
-- statement:
--   Let $U, V \subseteq \mathbb{R}^2$ be open sets, $h : U \to V$ a homeomorphism, $C \subseteq U$ compact, and $\varepsilon > 0$. Then there exist finite Euclidean complexes $K_1, K_2$ in $\mathbb{R}^2$ with $C \subseteq |K_1| \subseteq U$, $|K_2| \subseteq V$, and a PL homeomorphism $f : |K_1| \to |K_2|$ such that $\|f(x) - h(x)\| < \varepsilon$ for all $x \in C$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 6 (PL approximations of homeomorphisms).

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra

namespace Moise

theorem pl_approx_homeomorph_open_plane
    (U V : Set (EuclideanSpace ℝ (Fin 2))) (hU : IsOpen U) (hV : IsOpen V)
    (h : U ≃ₜ V) (C : Set (EuclideanSpace ℝ (Fin 2)))
    (hC_compact : IsCompact C) (hCU : C ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K₁ K₂ : EuclideanComplex 2) (hK₁U : K₁.polyhedron ⊆ U),
      K₁.IsFinite ∧ K₂.IsFinite ∧ C ⊆ K₁.polyhedron ∧ K₂.polyhedron ⊆ V ∧
      ∃ f : K₁.polyhedron ≃ₜ K₂.polyhedron,
        IsPLHomeomorph K₁ K₂ f ∧
        ∀ x : K₁.polyhedron, x.1 ∈ C →
          dist (f x).1 (h ⟨x.1, hK₁U x.2⟩).1 < ε := by sorry

end Moise
