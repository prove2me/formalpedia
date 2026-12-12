-- Prove2me | Theorems.hex_ad.hex_b0.Thm_ConvexBodyAffineGeometry_szasz_det_3x3_exact_identity
-- name    : ConvexBodyAffineGeometry.szasz_det_3x3_exact_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:42:49.214751+00:00
-- url     : https://prove2.me/theorems/adb0e1b8-72c0-561d-bc4a-fa9f78150448
-- title:
--   Szasz det 3x3 exact identity: Theorem 5.1(a3): Explicit 3x3 symmetric matrix-entry proof of Jacobi's complementary minor
-- statement:
--   Theorem 5.1(a3): Explicit 3x3 symmetric matrix-entry proof of Jacobi's complementary minor
--       identity and Szasz's (d=3, k=2) determinantal inequality (det B)^2 <= M_12 * M_13 * M_23.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.szasz_det_3x3_exact_identity` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L697-L735

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.szasz_det_3x3_exact_identity
    (a b c d e f : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hM12 : 0 ≤ a * b - d ^ 2) (hM13 : 0 ≤ a * c - e ^ 2) (hM23 : 0 ≤ b * c - f ^ 2)
    (hdet : 0 ≤ a * (b * c - f ^ 2) - d * (d * c - f * e) + e * (d * f - b * e)) :
    let M12 := a * b - d ^ 2
    let M13 := a * c - e ^ 2
    let M23 := b * c - f ^ 2
    let detB := a * (b * c - f ^ 2) - d * (d * c - f * e) + e * (d * f - b * e)
    M12 * M13 - a * detB = (a * f - d * e) ^ 2 ∧
    M12 * M23 - b * detB = (b * e - d * f) ^ 2 ∧
    M13 * M23 - c * detB = (c * d - e * f) ^ 2 ∧
    detB ^ 4 ≤ (M12 * M13 * M23) ^ 2 := by sorry
