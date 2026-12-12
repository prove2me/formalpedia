-- Prove2me | Theorems.hex_68.hex_32.Thm_ConvexBodyAffineGeometry_choose_pos
-- name    : ConvexBodyAffineGeometry.choose_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:43:00.739763+00:00
-- url     : https://prove2.me/theorems/683274a8-8384-5dad-ba73-cdf46f8ffd0b
-- title:
--   Choose pos (ARR-2026-3TRW19RFPG9X3A1C)
-- statement:
--   Formalized theorem `ConvexBodyAffineGeometry.choose_pos` from **Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitney-Szasz Ratios, and Isotropic-Constant Hierarchies** (`ARR-2026-3TRW19RFPG9X3A1C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L460-L469

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.choose_pos : ∀ N r, r ≤ N → 0 < choose N r := by sorry
