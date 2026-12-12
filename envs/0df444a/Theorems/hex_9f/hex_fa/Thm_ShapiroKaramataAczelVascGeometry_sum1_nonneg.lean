-- Prove2me | Theorems.hex_9f.hex_fa.Thm_ShapiroKaramataAczelVascGeometry_sum1_nonneg
-- name    : ShapiroKaramataAczelVascGeometry.sum1_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:09:37.440694+00:00
-- url     : https://prove2.me/theorems/9ffad8c8-96f9-57fc-a6a9-1716fabd42ff
-- title:
--   Sum1 nonneg (ARR-2026-0ECR78DGJ99QFTM1)
-- statement:
--   Formalized theorem `ShapiroKaramataAczelVascGeometry.sum1_nonneg` from **Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Towers, Aczel-Bellman-Popoviciu Lorentzian Cones, Rado-Popoviciu Mean Gaps, and Vasc-Schur-Motzkin Positivity Certificates** (`ARR-2026-0ECR78DGJ99QFTM1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L70-L77

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.sum1_nonneg {f : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → 0 ≤ f k) → 0 ≤ sum1 f n := by sorry
