-- Prove2me | Theorems.hex_b3.hex_54.Thm_ShapiroKaramataAczelVascGeometry_motzkin_hilbert17_three_square_multiplier_sos
-- name    : ShapiroKaramataAczelVascGeometry.motzkin_hilbert17_three_square_multiplier_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:12:26.608861+00:00
-- url     : https://prove2.me/theorems/b3541559-ba88-5fae-89a6-aa9d542e7dea
-- title:
--   Motzkin hilbert17 three square multiplier sos: **Theorem 25** (`motzkin_hilbert17_three_square_multiplier_sos`):
-- statement:
--   **Theorem 25** (`motzkin_hilbert17_three_square_multiplier_sos`):
--       Exact Artin-Hilbert-17 3-square rational SOS certificate for Motzkin's (1967) non-SOS
--       positive semidefinite polynomial `M(x, y) = x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1`:
--       (i) `(x^2 + y^2) * M(x, y) = x^2*y^2*(x^2 + y^2 - 2)^2 + (x^2*y - y)^2 + (x*y^2 - x)^2 ≥ 0`;
--       (ii) Global nonnegativity `0 ≤ M(x, y)` for ALL `x, y : Int`;
--       (iii) Exact zero characterization: `M(x, y) = 0 ↔ x^2 = 1 ∧ y^2 = 1` (the four corners `(±1, ±1)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.motzkin_hilbert17_three_square_multiplier_sos` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L979-L1037

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.motzkin_hilbert17_three_square_multiplier_sos (x y : Int) :
    let M := x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1;
    (x ^ 2 + y ^ 2) * M = x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2 - 2) ^ 2 + (x ^ 2 * y - y) ^ 2 + (x * y ^ 2 - x) ^ 2 ∧
    0 ≤ M ∧
    (M = 0 ↔ x ^ 2 = 1 ∧ y ^ 2 = 1) := by sorry
