-- Prove2me | Theorems.hex_cd.hex_88.Thm_ConvexBodyAffineGeometry_binomPrefix_mono
-- name    : ConvexBodyAffineGeometry.binomPrefix_mono
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:40:32.358931+00:00
-- url     : https://prove2.me/theorems/cd883da7-1635-5e78-80aa-82791da399cb
-- title:
--   Binom Prefix mono (ARR-2026-3TRW19RFPG9X3A1C)
-- statement:
--   Formalized theorem `ConvexBodyAffineGeometry.binomPrefix_mono` from **Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitney-Szasz Ratios, and Isotropic-Constant Hierarchies** (`ARR-2026-3TRW19RFPG9X3A1C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L449-L455

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.binomPrefix_mono (n : Nat) : ∀ a b, a ≤ b → binomPrefix n a ≤ binomPrefix n b := by sorry
