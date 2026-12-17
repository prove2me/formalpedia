-- Prove2me | Theorems.hex_ae.hex_fb.Thm_Moise_simplyConnected_closed_2manifold_sphere
-- name    : Moise.simplyConnected_closed_2manifold_sphere
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:02:38.027388+00:00
-- url     : https://prove2.me/theorems/aefb863c-4a2f-5ea8-9eaf-a68f9065009f
-- title:
--   Simply connected closed 2-manifolds are 2-spheres
-- statement:
--   Every compact, simply connected topological $2$-manifold $M$ without boundary is homeomorphic to $S^2$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 22, Theorem 11, p. 163.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra

namespace Moise

theorem simplyConnected_closed_2manifold_sphere (M : Type) [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary 2 M) (hcomp : CompactSpace M)
    (hsc : SimplyConnectedSpace M) (hbdry : manifoldBoundary 2 M = ∅) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by sorry

end Moise
