-- Prove2me | Theorems.hex_76.hex_ab.Thm_ShapiroKaramataAczelVascGeometry_vasc_heptagon_non_equilateral_root_zero
-- name    : ShapiroKaramataAczelVascGeometry.vasc_heptagon_non_equilateral_root_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:10:35.768971+00:00
-- url     : https://prove2.me/theorems/76ab3092-90a2-5a6b-8f07-5185e77e840e
-- title:
--   Vasc heptagon non equilateral root zero: **Theorem 23** (`vasc_heptagon_non_equilateral_root_zero`):
-- statement:
--   **Theorem 23** (`vasc_heptagon_non_equilateral_root_zero`):
--       Exact algebraic factorization along the heptagon rational curve
--       `(a, b, c) = (t^2 + t + 1, 4 - t^2, 2 - t)`:
--       `(a^2 + b^2 + c^2)^2 - 3*(a^3*b + b^3*c + c^3*a) = 7 * (t^2 + 3) * (t^3 + t^2 - 2*t - 1)^2 ≥ 0`,
--       proving exact vanishing at all three non-equilateral roots `t = 2*cos(2kπ/7)` (`k = 1, 2, 3`)
--       of the heptagon minimal polynomial `P₇(t) = t^3 + t^2 - 2*t - 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.vasc_heptagon_non_equilateral_root_zero` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L942-L959

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.vasc_heptagon_non_equilateral_root_zero (t : Int) :
    let a := t ^ 2 + t + 1;
    let b := 4 - t ^ 2;
    let c := 2 - t;
    let p7 := t ^ 3 + t ^ 2 - 2 * t - 1;
    (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 3 * (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a)
      = 7 * (t ^ 2 + 3) * p7 ^ 2 ∧
    a ^ 2 - b ^ 2 - a * b + 2 * b * c - c * a = (t + 5) * p7 ∧
    b ^ 2 - c ^ 2 - b * c + 2 * c * a - a * b = (2 * t - 4) * p7 ∧
    c ^ 2 - a ^ 2 - c * a + 2 * a * b - b * c = (-3 * t - 1) * p7 := by sorry
