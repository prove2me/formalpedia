-- Prove2me | Theorems.hex_d7.hex_7c.Thm_ShapiroKaramataAczelVascGeometry_shapiro_n14_strictly_positive_refutation
-- name    : ShapiroKaramataAczelVascGeometry.shapiro_n14_strictly_positive_refutation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:10:09.736808+00:00
-- url     : https://prove2.me/theorems/d77ca5bc-bcb0-591b-b7b8-8dbb79b9801d
-- title:
--   Shapiro n14 strictly positive refutation: **Theorem 5** (`shapiro_n14_strictly_positive_refutation`):
-- statement:
--   **Theorem 5** (`shapiro_n14_strictly_positive_refutation`):
--       Exact strictly-positive integer refutation of Shapiro's cyclic inequality at the sharp even
--       threshold `n = 14`: every entry of `shapiroWitness14` is strictly positive, its cross-multiplied
--       exact denominator is positive, and its exact cyclic sum satisfies `S₁₄ < 7` (`num < 7 * den`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.shapiro_n14_strictly_positive_refutation` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L268-L277

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.shapiro_n14_strictly_positive_refutation :
    shapiroWitness14.length = 14 ∧
    shapiroWitness14.all (fun x => decide (0 < x)) = true ∧
    0 < (shapiroSumExact shapiroWitness14).2 ∧
    (shapiroSumExact shapiroWitness14).1 < 7 * (shapiroSumExact shapiroWitness14).2 := by sorry
