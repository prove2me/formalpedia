-- Prove2me | Theorems.hex_8a.hex_70.Thm_ConvexBodyAffineGeometry_binomPrefix_succ_row
-- name    : ConvexBodyAffineGeometry.binomPrefix_succ_row
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:42:55.323497+00:00
-- url     : https://prove2.me/theorems/8a707a6d-44eb-576f-98c0-a7080d29215f
-- title:
--   Binom Prefix succ row: Helper: Pascal recurrence for binomial prefix sums
-- statement:
--   Helper: Pascal recurrence for binomial prefix sums.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.binomPrefix_succ_row` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L412-L426

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.binomPrefix_succ_row (n m : Nat) :
    binomPrefix (n + 1) (m + 1) = binomPrefix n (m + 1) + binomPrefix n m := by sorry
