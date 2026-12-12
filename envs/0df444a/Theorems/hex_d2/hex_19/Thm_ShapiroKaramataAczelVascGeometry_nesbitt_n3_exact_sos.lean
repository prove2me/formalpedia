-- Prove2me | Theorems.hex_d2.hex_19.Thm_ShapiroKaramataAczelVascGeometry_nesbitt_n3_exact_sos
-- name    : ShapiroKaramataAczelVascGeometry.nesbitt_n3_exact_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:10:56.860354+00:00
-- url     : https://prove2.me/theorems/d2198653-e158-50ee-80dc-a13b2af17b9f
-- title:
--   Nesbitt n3 exact sos: **Theorem 1** (`nesbitt_n3_exact_sos`):
-- statement:
--   **Theorem 1** (`nesbitt_n3_exact_sos`):
--       Exact cleared 3-term SOS identity for Nesbitt's (1903) inequality `∑ a/(b+c) ≥ 3/2`:
--       `2*(a*(a+b)*(c+a) + b*(b+c)*(a+b) + c*(c+a)*(b+c)) - 3*(a+b)*(b+c)*(c+a)
--        = (a+b)*(a-b)^2 + (b+c)*(b-c)^2 + (c+a)*(c-a)^2 ≥ 0`,
--       with exact biconditional equality iff `a = b ∧ b = c` for `a, b, c > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.nesbitt_n3_exact_sos` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L125-L152

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.nesbitt_n3_exact_sos (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c))
        - 3 * (a + b) * (b + c) * (c + a)
      = (a + b) * (a - b) ^ 2 + (b + c) * (b - c) ^ 2 + (c + a) * (c - a) ^ 2 ∧
    3 * (a + b) * (b + c) * (c + a)
      ≤ 2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c)) ∧
    (2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c))
        = 3 * (a + b) * (b + c) * (c + a) ↔ a = b ∧ b = c) := by sorry
