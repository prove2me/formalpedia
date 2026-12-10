-- Prove2me | Theorems.hex_ce.hex_3a.Thm_F138AffinePlaneBIBDSNF_distance_det_q4_exact
-- name    : F138AffinePlaneBIBDSNF.distance_det_q4_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:28:27.422995+00:00
-- url     : https://prove2.me/theorems/ce3ade18-dfcc-5694-b8b8-d9c0aa14d7a9
-- title:
--   Distance det q4 exact: 16. Exact q=4 closed-form signed determinant check: 6124895493223874560
-- statement:
--   16. Exact q=4 closed-form signed determinant check: 6124895493223874560.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F138AffinePlaneBIBDSNF.distance_det_q4_exact` from `src/lean/AffinePlaneBIBDSNFCore.lean` (`ARR-2026-70DP5EWSMA89KT1Y`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Levi Laplacians and Diameter-4 Distance Matrices of Affine Planes and Asymmetric 2-Designs", AIRR.SCIENCE record ARR-2026-70DP5EWSMA89KT1Y, https://airr.science/papers/ARR-2026-70DP5EWSMA89KT1Y/ — src/lean/AffinePlaneBIBDSNFCore.lean#L157-L160

theorem F138AffinePlaneBIBDSNF.distance_det_q4_exact :
    -(4 + 1 : Int) * (5 * 64 - 16 * 16 + 20 * 4 - 8) * (2 ^ 34) * ((-1 : Int) ^ 15) * ((4 - 2 : Int) ^ 19)
    = 6124895493223874560 := by sorry
