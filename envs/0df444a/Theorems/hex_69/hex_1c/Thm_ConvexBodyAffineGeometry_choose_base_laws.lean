-- Prove2me | Theorems.hex_69.hex_1c.Thm_ConvexBodyAffineGeometry_choose_base_laws
-- name    : ConvexBodyAffineGeometry.choose_base_laws
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:40:26.063491+00:00
-- url     : https://prove2.me/theorems/691c3c6e-cf6f-59bf-8e70-998bb48c0724
-- title:
--   Choose base laws (ARR-2026-3TRW19RFPG9X3A1C)
-- statement:
--   Formalized theorem `ConvexBodyAffineGeometry.choose_base_laws` from **Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitney-Szasz Ratios, and Isotropic-Constant Hierarchies** (`ARR-2026-3TRW19RFPG9X3A1C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L351-L379

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.choose_base_laws :
    (∀ n, choose n 0 = 1) ∧
    (∀ n, choose n n = 1) ∧
    (∀ n k, n < k → choose n k = 0) := by sorry
