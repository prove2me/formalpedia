-- Prove2me | Theorems.hex_64.hex_71.Thm_ConvexBodyAffineGeometry_hadamard_3x3_schur_deficit
-- name    : ConvexBodyAffineGeometry.hadamard_3x3_schur_deficit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:41:49.019263+00:00
-- url     : https://prove2.me/theorems/64714240-af40-54e2-ae40-22553f4303f2
-- title:
--   Hadamard 3x3 schur deficit: Theorem 5.1(a2): Explicit 3x3 symmetric matrix-entry Schur-complement proof of Hadamard's
-- statement:
--   Theorem 5.1(a2): Explicit 3x3 symmetric matrix-entry Schur-complement proof of Hadamard's
--       inequality det(B) <= a*b*c for every 3x3 SPD matrix B = [[a, d, e], [d, b, f], [e, f, c]].
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.hadamard_3x3_schur_deficit` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L673-L695

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.hadamard_3x3_schur_deficit
    (a b c d e f : Int) (ha : 0 < a) (hc : 0 < c) (hM12 : 0 ≤ a * b - d ^ 2) :
    let detB := a * (b * c - f ^ 2) - d * (d * c - f * e) + e * (d * f - b * e)
    a * (a * b * c - detB) = a * c * d ^ 2 + (a * f - d * e) ^ 2 + (a * b - d ^ 2) * e ^ 2 ∧
    detB ≤ a * b * c := by sorry
