-- Prove2me | Theorems.hex_81.hex_e4.Thm_ConvexBodyAffineGeometry_binomPrefix_complement
-- name    : ConvexBodyAffineGeometry.binomPrefix_complement
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:43:19.062153+00:00
-- url     : https://prove2.me/theorems/81e47f02-ae47-5ff5-b475-ff5840670e9b
-- title:
--   Binom Prefix complement: Helper: Symmetric identity binomPrefix (n+k) n + binomPrefix (n+k) (k-1) = 2^(n+k) for 1 <= k
-- statement:
--   Helper: Symmetric identity binomPrefix (n+k) n + binomPrefix (n+k) (k-1) = 2^(n+k) for 1 <= k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.binomPrefix_complement` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L471-L498

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.binomPrefix_complement (n k : Nat) (hk1 : 1 ≤ k) :
    binomPrefix (n + k) n + binomPrefix (n + k) (k - 1) = 2 ^ (n + k) := by sorry
