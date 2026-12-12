-- Prove2me | Theorems.hex_b4.hex_7d.Thm_ConvexBodyAffineGeometry_ellipsoid_section_projection_attainment_2d
-- name    : ConvexBodyAffineGeometry.ellipsoid_section_projection_attainment_2d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:42:06.985963+00:00
-- url     : https://prove2.me/theorems/b47d4148-b5cb-5d88-89f7-12ba7634f917
-- title:
--   Ellipsoid section projection attainment 2d: Theorem 6.1(a2): Explicit 2D quadratic-form proof of Kantorovich's exact deficit identity
-- statement:
--   Theorem 6.1(a2): Explicit 2D quadratic-form proof of Kantorovich's exact deficit identity
--       and bisector attainment characterization for arbitrary eigenvalues 0 < lam1 <= lam2 and
--       vector u = (x, y): (lam1 + lam2)^2 * ||u||^4 - 4 * (u^T A u) * (lam1*lam2 * u^T A^{-1} u)
--       = (lam2 - lam1)^2 * (x^2 - y^2)^2 >= 0, with equality (when lam1 < lam2) iff x^2 = y^2
--       (i.e. u lies on the exact bisectors (v_max +- v_min)/sqrt(2)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.ellipsoid_section_projection_attainment_2d` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L972-L1025

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.ellipsoid_section_projection_attainment_2d
    (lam1 lam2 x y : Int) (h1 : 0 < lam1) (h12 : lam1 ≤ lam2) :
    let uAu := lam1 * x ^ 2 + lam2 * y ^ 2
    let uAinvu := lam2 * x ^ 2 + lam1 * y ^ 2
    let normSq := x ^ 2 + y ^ 2
    0 ≤ uAu ∧ 0 ≤ uAinvu ∧
    (lam1 + lam2) ^ 2 * normSq ^ 2 - 4 * uAu * uAinvu
      = (lam2 - lam1) ^ 2 * (x ^ 2 - y ^ 2) ^ 2 ∧
    4 * uAu * uAinvu ≤ (lam1 + lam2) ^ 2 * normSq ^ 2 ∧
    (lam1 < lam2 → (4 * uAu * uAinvu = (lam1 + lam2) ^ 2 * normSq ^ 2 ↔ x ^ 2 = y ^ 2)) := by sorry
