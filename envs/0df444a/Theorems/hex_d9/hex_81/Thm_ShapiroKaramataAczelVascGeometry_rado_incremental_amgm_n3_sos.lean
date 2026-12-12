-- Prove2me | Theorems.hex_d9.hex_81.Thm_ShapiroKaramataAczelVascGeometry_rado_incremental_amgm_n3_sos
-- name    : ShapiroKaramataAczelVascGeometry.rado_incremental_amgm_n3_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:11:50.345989+00:00
-- url     : https://prove2.me/theorems/d9817752-4aff-51e0-8470-eab4e0c45244
-- title:
--   Rado incremental amgm n3 sos: **Theorem 18** (`rado_incremental_amgm_n3_sos`):
-- statement:
--   **Theorem 18** (`rado_incremental_amgm_n3_sos`):
--       Exact Rado (1935) `n = 3` additive incremental AM-GM tower identity (`3*(A₃ - G₃) ≥ 2*(A₂ - G₂)`
--       with `a = x^6`, `b = y^6`, `c = z^6`, `G₂ = x^3*y^3`, `G₃ = x^2*y^2*z^2`):
--       `z^6 + 2*x^3*y^3 - 3*x^2*y^2*z^2 = (z^2 - x*y)^2 * (z^2 + 2*x*y) ≥ 0`,
--       with exact biconditional equality iff `z^2 = x*y` for `x, y, z > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.rado_incremental_amgm_n3_sos` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L804-L833

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.rado_incremental_amgm_n3_sos (x y z : Int) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    z ^ 6 + 2 * x ^ 3 * y ^ 3 - 3 * x ^ 2 * y ^ 2 * z ^ 2 = (z ^ 2 - x * y) ^ 2 * (z ^ 2 + 2 * x * y) ∧
    3 * x ^ 2 * y ^ 2 * z ^ 2 ≤ z ^ 6 + 2 * x ^ 3 * y ^ 3 ∧
    (z ^ 6 + 2 * x ^ 3 * y ^ 3 = 3 * x ^ 2 * y ^ 2 * z ^ 2 ↔ z ^ 2 = x * y) := by sorry
