-- Prove2me | Theorems.hex_d7.hex_24.Thm_ConvexBodyAffineGeometry_binom_pascal_sym
-- name    : ConvexBodyAffineGeometry.binom_pascal_sym
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:42:37.377812+00:00
-- url     : https://prove2.me/theorems/d7249d5e-ccaa-54f7-bea1-a26488f0ecf5
-- title:
--   Binom pascal sym: Theorem 4.1(a1): Structural Nat induction establishing binomial boundary, Pascal vanishings,
-- statement:
--   Theorem 4.1(a1): Structural Nat induction establishing binomial boundary, Pascal vanishings,
--       and full binomial symmetry C(N, r) = C(N, N - r).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.binom_pascal_sym` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L403-L410

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.binom_pascal_sym :
    (∀ n, choose n 0 = 1) ∧
    (∀ n, choose n n = 1) ∧
    (∀ n k, n < k → choose n k = 0) ∧
    (∀ N r, r ≤ N → choose N r = choose N (N - r)) := by sorry
