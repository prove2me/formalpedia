-- Prove2me | Theorems.hex_6f.hex_44.Thm_ShapiroKaramataAczelVascGeometry_popoviciu_incremental_amgm_n3_sos
-- name    : ShapiroKaramataAczelVascGeometry.popoviciu_incremental_amgm_n3_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:12:01.898855+00:00
-- url     : https://prove2.me/theorems/6f4422dc-0396-5bca-8b6e-50a4a62c91b0
-- title:
--   Popoviciu incremental amgm n3 sos: **Theorem 20** (`popoviciu_incremental_amgm_n3_sos`):
-- statement:
--   **Theorem 20** (`popoviciu_incremental_amgm_n3_sos`):
--       Exact Popoviciu `n = 3` multiplicative incremental AM-GM tower identity
--       (`(A₃/G₃)^3 ≥ (A₂/G₂)^2`, cleared by `108*a*b*c`):
--       `4*(a + b + c)^3 - 27*(a + b)^2*c = (a + b - 2*c)^2 * (4*a + 4*b + c) ≥ 0`,
--       with exact biconditional equality iff `a + b = 2*c` for `a, b, c > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.popoviciu_incremental_amgm_n3_sos` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L861-L884

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.popoviciu_incremental_amgm_n3_sos (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    4 * (a + b + c) ^ 3 - 27 * (a + b) ^ 2 * c = (a + b - 2 * c) ^ 2 * (4 * a + 4 * b + c) ∧
    27 * (a + b) ^ 2 * c ≤ 4 * (a + b + c) ^ 3 ∧
    (4 * (a + b + c) ^ 3 = 27 * (a + b) ^ 2 * c ↔ a + b = 2 * c) := by sorry
