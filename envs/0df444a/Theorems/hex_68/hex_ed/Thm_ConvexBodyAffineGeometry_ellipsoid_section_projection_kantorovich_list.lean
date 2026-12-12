-- Prove2me | Theorems.hex_68.hex_ed.Thm_ConvexBodyAffineGeometry_ellipsoid_section_projection_kantorovich_list
-- name    : ConvexBodyAffineGeometry.ellipsoid_section_projection_kantorovich_list
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:42:00.757752+00:00
-- url     : https://prove2.me/theorems/68edc619-0951-504e-b3c9-d0805421b13f
-- title:
--   Ellipsoid section projection kantorovich list: Theorem 6.1(a1): Structural list induction proving the Kantorovich ellipsoidal
-- statement:
--   Theorem 6.1(a1): Structural list induction proving the Kantorovich ellipsoidal
--       section-to-projection lower bound 4*m*M*(sum w_i*lam_i)*(sum w_i*inv_i) <= P*(m + M)^2*(sum w_i)^2
--       for arbitrary dimension d (encoded via cleared-denominator triples (w_i, lam_i, inv_i) with lam_i*inv_i = P).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.ellipsoid_section_projection_kantorovich_list` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L877-L970

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.ellipsoid_section_projection_kantorovich_list
    (m M P : Int) (hm : 0 < m) (hM : m ≤ M) (hP : 0 < P)
    (modes : List (Int × Int × Int))
    (hmodes : ∀ t ∈ modes, 0 ≤ t.1 ∧ m ≤ t.2.1 ∧ t.2.1 ≤ M ∧ t.2.1 * t.2.2 = P) :
    let W := modes.foldr (fun t acc => t.1 + acc) 0
    let S1 := modes.foldr (fun t acc => t.1 * t.2.1 + acc) 0
    let Sm1 := modes.foldr (fun t acc => t.1 * t.2.2 + acc) 0
    4 * m * M * S1 * Sm1 ≤ P * (m + M) ^ 2 * W ^ 2 := by sorry
