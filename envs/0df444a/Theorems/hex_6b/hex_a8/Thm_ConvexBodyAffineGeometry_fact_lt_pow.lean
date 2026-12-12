-- Prove2me | Theorems.hex_6b.hex_a8.Thm_ConvexBodyAffineGeometry_fact_lt_pow
-- name    : ConvexBodyAffineGeometry.fact_lt_pow
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:40:50.471214+00:00
-- url     : https://prove2.me/theorems/6ba8f6a4-a854-5b28-a802-7764f4718789
-- title:
--   Fact lt pow (ARR-2026-3TRW19RFPG9X3A1C)
-- statement:
--   Formalized theorem `ConvexBodyAffineGeometry.fact_lt_pow` from **Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitney-Szasz Ratios, and Isotropic-Constant Hierarchies** (`ARR-2026-3TRW19RFPG9X3A1C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L746-L758

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.fact_lt_pow : ∀ k : Nat, 1 ≤ k → fact k < (k + 1) ^ k := by sorry
