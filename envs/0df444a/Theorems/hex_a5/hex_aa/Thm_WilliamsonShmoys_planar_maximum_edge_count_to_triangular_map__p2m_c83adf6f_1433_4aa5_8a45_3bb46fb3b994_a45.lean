-- Prove2me | Theorems.hex_a5.hex_aa.Thm_WilliamsonShmoys_planar_maximum_edge_count_to_triangular_map__p2m_c83adf6f_1433_4aa5_8a45_3bb46fb3b994_a45
-- name    : WilliamsonShmoys.planar_maximum_edge_count_to_triangular_map__p2m_c83adf6f_1433_4aa5_8a45_3bb46fb3b994_a45
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T11:17:43.849908+00:00
-- url     : https://prove2.me/theorems/a5aa844d-3de6-493d-889d-66e8736d1b42
-- title:
--   A drawable graph with the maximal planar edge count has a finite triangular map
-- statement:
--   For a finite ordered vertex type with at least three vertices, any graph with a crossing-free drawing and exactly 3|V|−6 edges admits a finite triangular map. The count includes the boundary case of the three-vertex triangle. This isolates the drawing-to-map construction from the parent’s maximality argument. A proof route extracts cyclic orders of incident darts from the arcs, obtains facial walks, applies Euler’s formula and the extremal edge count to show the faces are triangles, then packages the faces and verifies the dart, corner, connectedness, and rotation fields. The remaining core is proving that extraction and those field laws for the exact drawing predicate.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_6f.hex_5c.Def_WilliamsonShmoys_TriangularMap
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_maximum_edge_count_to_triangular_map__p2m_c83adf6f_1433_4aa5_8a45_3bb46fb3b994_a45
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hV : 3 ≤ Fintype.card V)
    (hcount : H.edgeSet.ncard + 6 = 3 * Fintype.card V) :
    ∃ (m : Nat), Nonempty (WilliamsonShmoys.TriangularMap H (Fin m)) := by sorry
