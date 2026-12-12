-- Prove2me | Theorems.hex_96.hex_78.Thm_ShapiroKaramataAczelVascGeometry_mul_pos_eq_zero_right
-- name    : ShapiroKaramataAczelVascGeometry.mul_pos_eq_zero_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:09:28.457215+00:00
-- url     : https://prove2.me/theorems/9678bb41-3b62-5b27-9987-6b9921483512
-- title:
--   Mul pos eq zero right (ARR-2026-0ECR78DGJ99QFTM1)
-- statement:
--   Formalized theorem `ShapiroKaramataAczelVascGeometry.mul_pos_eq_zero_right` from **Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Towers, Aczel-Bellman-Popoviciu Lorentzian Cones, Rado-Popoviciu Mean Gaps, and Vasc-Schur-Motzkin Positivity Certificates** (`ARR-2026-0ECR78DGJ99QFTM1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L55-L58

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.mul_pos_eq_zero_right {a b : Int} (ha : 0 < a) (h : a * b = 0) : b = 0 := by sorry
