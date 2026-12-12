-- Prove2me | Theorems.hex_d4.hex_9c.Thm_ConvexBodyAffineGeometry_cube_diagonal_sections_exact_ordering
-- name    : ConvexBodyAffineGeometry.cube_diagonal_sections_exact_ordering
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:41:02.041835+00:00
-- url     : https://prove2.me/theorems/d49cdd78-862b-5d87-aab4-94060185986d
-- title:
--   Cube diagonal sections exact ordering: Proposition 6.2: Direct evaluation of the classical Polya-Hensley-Ball alternating sum S_k^2
-- statement:
--   Proposition 6.2: Direct evaluation of the classical Polya-Hensley-Ball alternating sum S_k^2
--       from choose and fact, certifying the exact non-monotone ordering
--       S_1^2 = 1 < S_3^2 = 27/16 < S_4^2 = 16/9 < S_5^2 = 66125/36864 < 6/pi < 2 = S_2^2
--       for every pi in [314/100, 315/100].
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.cube_diagonal_sections_exact_ordering` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L1098-L1117

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.cube_diagonal_sections_exact_ordering
    (piN : Int) (hlo : 314 ≤ piN) (hhi : piN ≤ 315) :
    cubeSecSqNum 1 * cubeSecSqDen 3 < cubeSecSqNum 3 * cubeSecSqDen 1 ∧
    cubeSecSqNum 3 * cubeSecSqDen 4 < cubeSecSqNum 4 * cubeSecSqDen 3 ∧
    cubeSecSqNum 4 * cubeSecSqDen 5 < cubeSecSqNum 5 * cubeSecSqDen 4 ∧
    cubeSecSqNum 5 * piN < 600 * cubeSecSqDen 5 ∧
    600 * cubeSecSqDen 2 < cubeSecSqNum 2 * piN := by sorry
