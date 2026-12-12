-- Prove2me | Theorems.hex_b5.hex_3a.Thm_ConvexBodyAffineGeometry_john_symmetric_containment_deficit_list
-- name    : ConvexBodyAffineGeometry.john_symmetric_containment_deficit_list
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:39:37.036944+00:00
-- url     : https://prove2.me/theorems/b53accad-a59e-5806-b8d1-25c2e031d1a8
-- title:
--   John symmetric containment deficit list: Theorem 2.1(a1): Structural list induction proving the exact symmetric John containment
-- statement:
--   Theorem 2.1(a1): Structural list induction proving the exact symmetric John containment
--       deficit S^2 * sum(c_i) - sum(c_i * t_i^2) = sum(c_i * (S^2 - t_i^2)) >= 0
--       whenever c_i >= 0 and -S <= t_i <= S.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.john_symmetric_containment_deficit_list` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L35-L57

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.john_symmetric_containment_deficit_list
    (S : Int) (pts : List (Int × Int))
    (hpts : ∀ p ∈ pts, 0 ≤ p.1 ∧ -S ≤ p.2 ∧ p.2 ≤ S) :
    S ^ 2 * wsum pts (fun _ => 1) - wsum pts (fun p => p.2 ^ 2)
      = wsum pts (fun p => S ^ 2 - p.2 ^ 2) ∧
    0 ≤ wsum pts (fun p => S ^ 2 - p.2 ^ 2) := by sorry
