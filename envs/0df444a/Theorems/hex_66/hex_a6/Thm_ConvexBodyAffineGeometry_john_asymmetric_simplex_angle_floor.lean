-- Prove2me | Theorems.hex_66.hex_a6.Thm_ConvexBodyAffineGeometry_john_asymmetric_simplex_angle_floor
-- name    : ConvexBodyAffineGeometry.john_asymmetric_simplex_angle_floor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:42:31.108801+00:00
-- url     : https://prove2.me/theorems/66a6a330-97b5-5d63-a337-1944586fe847
-- title:
--   John asymmetric simplex angle floor: Theorem 2.1(b2): List-based weighted Rankin-John negative contact-angle strengthening:
-- statement:
--   Theorem 2.1(b2): List-based weighted Rankin-John negative contact-angle strengthening:
--       for any weight list cs with d = sum c_i, S2 = sum c_i^2, m = length cs, and cleared-denominator
--       minimum off-diagonal inner product gN / gD (gD > 0) satisfying the balance ceiling
--       gD * S2 + gN * (d^2 - S2) <= 0 with 0 < d^2 - S2 and 0 < S2, the weighted ceiling
--       -S2 / (d^2 - S2) strictly strengthens Rankin's uniform bound -1 / (m - 1), forcing
--       gN * (m - 1) <= -gD (and gN * (d^2 - S2) <= -gD * S2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.john_asymmetric_simplex_angle_floor` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L190-L234

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.john_asymmetric_simplex_angle_floor
    (cs : List Int) (gN gD : Int)
    (hgD : 0 < gD) (hS2 : 0 < sumSqL cs)
    (hden : 0 < (sumL cs) ^ 2 - sumSqL cs)
    (hbal : gD * sumSqL cs + gN * ((sumL cs) ^ 2 - sumSqL cs) ≤ 0) :
    let d := sumL cs
    let S2 := sumSqL cs
    let m : Int := (cs.length : Int)
    d ^ 2 - S2 ≤ (m - 1) * S2 ∧
    gN * (d ^ 2 - S2) ≤ -(gD * S2) ∧
    gN * (m - 1) ≤ -gD := by sorry
