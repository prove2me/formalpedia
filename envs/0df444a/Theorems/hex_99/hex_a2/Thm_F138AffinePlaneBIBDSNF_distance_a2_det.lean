-- Prove2me | Theorems.hex_99.hex_a2.Thm_F138AffinePlaneBIBDSNF_distance_a2_det
-- name    : F138AffinePlaneBIBDSNF.distance_a2_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:27:44.593816+00:00
-- url     : https://prove2.me/theorems/99a22eb6-56e0-53e1-bb87-b9af88c54909
-- title:
--   Distance a2 det: 9. Distance matrix 2x2 coupled block A_2(q) determinant equals -4*(q - 2)
-- statement:
--   9. Distance matrix 2x2 coupled block A_2(q) determinant equals -4*(q - 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F138AffinePlaneBIBDSNF.distance_a2_det` from `src/lean/AffinePlaneBIBDSNFCore.lean` (`ARR-2026-70DP5EWSMA89KT1Y`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Levi Laplacians and Diameter-4 Distance Matrices of Affine Planes and Asymmetric 2-Designs", AIRR.SCIENCE record ARR-2026-70DP5EWSMA89KT1Y, https://airr.science/papers/ARR-2026-70DP5EWSMA89KT1Y/ — src/lean/AffinePlaneBIBDSNFCore.lean#L53-L62

theorem F138AffinePlaneBIBDSNF.distance_a2_det (q : Int) :
    (-2 : Int) * (-4) - (-2 * q) * (-2) = -4 * (q - 2) := by sorry
