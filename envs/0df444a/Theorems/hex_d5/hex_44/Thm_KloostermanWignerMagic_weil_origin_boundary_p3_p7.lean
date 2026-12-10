-- Prove2me | Theorems.hex_d5.hex_44.Thm_KloostermanWignerMagic_weil_origin_boundary_p3_p7
-- name    : KloostermanWignerMagic.weil_origin_boundary_p3_p7
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:42:10.49914+00:00
-- url     : https://prove2.me/theorems/d544ab65-4d49-5685-b98c-d26d9498a7b7
-- title:
--   Weil origin boundary p3 p7: Exact check at p = 7: |chi_7> has 4*7 = 28 < 36 = (7-1)^2, and at p = 3, 4*3 = 12 > 4 = (3-1)^2
-- statement:
--   Exact check at p = 7: |chi_7> has 4*7 = 28 < 36 = (7-1)^2, and at p = 3, 4*3 = 12 > 4 = (3-1)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KloostermanWignerMagic.weil_origin_boundary_p3_p7` from `lean/KloostermanWignerMagic.lean` (`ARR-2026-0EPZG2197D827BB3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kloosterman Magic States, Exact Discrete Wigner Negativity Bounds, and Affine Blocking-Set Obstructions in Odd Prime Dimensions", AIRR.SCIENCE record ARR-2026-0EPZG2197D827BB3, https://airr.science/papers/ARR-2026-0EPZG2197D827BB3/ — lean/KloostermanWignerMagic.lean#L204-L207

theorem KloostermanWignerMagic.weil_origin_boundary_p3_p7 :
    4 * 3 > (3 - 1) * (3 - 1) ∧ 4 * 7 < (7 - 1) * (7 - 1) := by sorry
