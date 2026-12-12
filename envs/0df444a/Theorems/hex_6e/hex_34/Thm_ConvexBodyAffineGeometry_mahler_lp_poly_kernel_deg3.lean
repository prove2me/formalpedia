-- Prove2me | Theorems.hex_6e.hex_34.Thm_ConvexBodyAffineGeometry_mahler_lp_poly_kernel_deg3
-- name    : ConvexBodyAffineGeometry.mahler_lp_poly_kernel_deg3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:41:17.178439+00:00
-- url     : https://prove2.me/theorems/6e34e800-5f56-5d04-9e54-d48412d86816
-- title:
--   Mahler lp poly kernel deg3: Theorem 3.1(a2): Exact degree-3 polynomial Taylor truncation of 6*(e^{d*y} - 1 - d*(e^y - 1))
-- statement:
--   Theorem 3.1(a2): Exact degree-3 polynomial Taylor truncation of 6*(e^{d*y} - 1 - d*(e^y - 1))
--       equals d*(d - 1)*y^2*(3 + (d + 1)*y) > 0 for all d >= 2 and y > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.mahler_lp_poly_kernel_deg3` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L256-L272

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.mahler_lp_poly_kernel_deg3
    (d y : Int) (hd : 2 ≤ d) (hy : 0 < y) :
    (6 * d * y + 3 * (d * y) ^ 2 + (d * y) ^ 3) - d * (6 * y + 3 * y ^ 2 + y ^ 3)
      = d * (d - 1) * y ^ 2 * (3 + (d + 1) * y) ∧
    0 < d * (d - 1) * y ^ 2 * (3 + (d + 1) * y) := by sorry
