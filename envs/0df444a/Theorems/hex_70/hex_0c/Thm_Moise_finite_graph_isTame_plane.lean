-- Prove2me | Theorems.hex_70.hex_0c.Thm_Moise_finite_graph_isTame_plane
-- name    : Moise.finite_graph_isTame_plane
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:00:44.362673+00:00
-- url     : https://prove2.me/theorems/700c0a47-2999-5cd8-baf1-175f5613d508
-- title:
--   Tameness of finite topological graphs in $\mathbb{R}^2$
-- statement:
--   Every subset $X \subseteq \mathbb{R}^2$ homeomorphic to the polyhedron of a finite $1$-dimensional Euclidean complex (a finite topological graph) is tame in $\mathbb{R}^2$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 10, Theorem 8, pp. 76–77.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_7a.hex_b5.Def_Moise_Tame2D

namespace Moise

theorem finite_graph_isTame_plane {m : ℕ}
    (K : EuclideanComplex m) (hfin : K.IsFinite) (hdim : ∀ σ ∈ K.simplices, σ.dim ≤ 1)
    (X : Set (EuclideanSpace ℝ (Fin 2))) (hhomeo : Nonempty (K.polyhedron ≃ₜ X)) :
    IsTameInPlane X := by sorry

end Moise
