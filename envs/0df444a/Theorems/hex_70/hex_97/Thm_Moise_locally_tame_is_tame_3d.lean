-- Prove2me | Theorems.hex_70.hex_97.Thm_Moise_locally_tame_is_tame_3d
-- name    : Moise.locally_tame_is_tame_3d
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T17:23:41.19976+00:00
-- url     : https://prove2.me/theorems/70970348-79c9-5f3d-920b-42bd8bf676e3
-- title:
--   Bing–Moise Theorem: Locally Tame Implies Tame in 3-Manifolds (Theorem 36.4)
-- statement:
--   In a PL $3$-manifold $|K|$ without boundary, every closed locally tame subset $L \subseteq |K|$ is tame in $|K|$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 36, Theorem 36.4 (Bing–Moise), p. 254

import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_5f.hex_8a.Def_Moise_Triangulation3D

namespace Moise

theorem locally_tame_is_tame_3d {m : ℕ}
    (K : EuclideanComplex m)
    (hM : IsTriangulatedManifold 3 K) (hnobd : manifoldBoundary 3 K.polyhedron = ∅)
    (L : Set K.polyhedron) (hL_closed : IsClosed L) (hlt : IsLocallyTameIn K L) :
    IsTameInManifold K L := by sorry

end Moise
