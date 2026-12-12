-- Prove2me | Theorems.hex_62.hex_c4.Thm_ConvexBodyAffineGeometry_sq_nonneg
-- name    : ConvexBodyAffineGeometry.sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:39:14.301423+00:00
-- url     : https://prove2.me/theorems/62c46c00-87b3-5be5-b32a-83102716c9a0
-- title:
--   Sq nonneg: ! ### Private Algebraic Helpers
-- statement:
--   ! ### Private Algebraic Helpers
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.sq_nonneg` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L16-L21

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.sq_nonneg (x : Int) : 0 ≤ x ^ 2 := by sorry
