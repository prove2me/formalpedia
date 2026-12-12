-- Prove2me | Theorems.hex_98.hex_4b.Thm_ShapiroKaramataAczelVascGeometry_vasc_quartic_cyclic_three_square_sos
-- name    : ShapiroKaramataAczelVascGeometry.vasc_quartic_cyclic_three_square_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:12:14.673614+00:00
-- url     : https://prove2.me/theorems/984bb560-b7cf-5c83-ba33-133bdd58e380
-- title:
--   Vasc quartic cyclic three square sos: **Theorem 22** (`vasc_quartic_cyclic_three_square_sos`):
-- statement:
--   **Theorem 22** (`vasc_quartic_cyclic_three_square_sos`):
--       Exact 3-square cyclic SOS identity for Vasc's (Cirtoaje 2006) quartic inequality,
--       valid for ALL integers (and reals) `a, b, c` without sign restrictions:
--       `2*((a^2 + b^2 + c^2)^2 - 3*(a^3*b + b^3*c + c^3*a))
--        = (a^2 - b^2 - a*b + 2*b*c - c*a)^2
--          + (b^2 - c^2 - b*c + 2*c*a - a*b)^2
--          + (c^2 - a^2 - c*a + 2*a*b - b*c)^2 ≥ 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.vasc_quartic_cyclic_three_square_sos` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L920-L940

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.vasc_quartic_cyclic_three_square_sos (a b c : Int) :
    2 * ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 3 * (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a))
      = (a ^ 2 - b ^ 2 - a * b + 2 * b * c - c * a) ^ 2
        + (b ^ 2 - c ^ 2 - b * c + 2 * c * a - a * b) ^ 2
        + (c ^ 2 - a ^ 2 - c * a + 2 * a * b - b * c) ^ 2 ∧
    3 * (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a) ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by sorry
