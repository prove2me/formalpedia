-- Prove2me | Theorems.hex_d2.hex_3c.Thm_ShapiroKaramataAczelVascGeometry_mordell_shapiro_n4_cauchy_schwarz_sos
-- name    : ShapiroKaramataAczelVascGeometry.mordell_shapiro_n4_cauchy_schwarz_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:11:02.768127+00:00
-- url     : https://prove2.me/theorems/d23ce50a-3eef-5a38-afcb-dc75036d5a59
-- title:
--   Mordell shapiro n4 cauchy schwarz sos: **Theorem 2** (`mordell_shapiro_n4_cauchy_schwarz_sos`):
-- statement:
--   **Theorem 2** (`mordell_shapiro_n4_cauchy_schwarz_sos`):
--       Exact 2-square SOS certifying Mordell-Shapiro (`n = 4`):
--       `(a + b + c + d)^2 - 2*(a*(b+c) + b*(c+d) + c*(d+a) + d*(a+b)) = (a - c)^2 + (b - d)^2 ≥ 0`,
--       with exact biconditional equality iff `a = c ∧ b = d`. Combined with Cauchy-Schwarz
--       (Theorem 4), this certifies `∑_{cyc} x_i / (x_{i+1} + x_{i+2}) ≥ 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.mordell_shapiro_n4_cauchy_schwarz_sos` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L154-L175

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.mordell_shapiro_n4_cauchy_schwarz_sos (a b c d : Int) :
    (a + b + c + d) ^ 2 - 2 * (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b))
      = (a - c) ^ 2 + (b - d) ^ 2 ∧
    2 * (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b)) ≤ (a + b + c + d) ^ 2 ∧
    ((a + b + c + d) ^ 2 = 2 * (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b))
      ↔ a = c ∧ b = d) := by sorry
