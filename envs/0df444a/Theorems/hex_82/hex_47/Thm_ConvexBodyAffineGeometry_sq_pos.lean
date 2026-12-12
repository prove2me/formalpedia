-- Prove2me | Theorems.hex_82.hex_47.Thm_ConvexBodyAffineGeometry_sq_pos
-- name    : ConvexBodyAffineGeometry.sq_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:39:24.941893+00:00
-- url     : https://prove2.me/theorems/82474a6f-9e8e-598d-83ef-76d436baa2db
-- title:
--   Sq pos (ARR-2026-3TRW19RFPG9X3A1C)
-- statement:
--   Formalized theorem `ConvexBodyAffineGeometry.sq_pos` from **Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitney-Szasz Ratios, and Isotropic-Constant Hierarchies** (`ARR-2026-3TRW19RFPG9X3A1C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L23-L25

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.sq_pos {x : Int} (hx : 0 < x) : 0 < x ^ 2 := by sorry
