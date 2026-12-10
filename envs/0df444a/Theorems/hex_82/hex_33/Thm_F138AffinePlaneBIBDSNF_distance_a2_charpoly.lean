-- Prove2me | Theorems.hex_82.hex_33.Thm_F138AffinePlaneBIBDSNF_distance_a2_charpoly
-- name    : F138AffinePlaneBIBDSNF.distance_a2_charpoly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:27:50.494475+00:00
-- url     : https://prove2.me/theorems/82337a87-a54f-5f4b-be1a-f60685e3c0a1
-- title:
--   Distance a2 charpoly: 10. Distance matrix 2x2 coupled characteristic polynomial trace/det identity
-- statement:
--   10. Distance matrix 2x2 coupled characteristic polynomial trace/det identity.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F138AffinePlaneBIBDSNF.distance_a2_charpoly` from `src/lean/AffinePlaneBIBDSNFCore.lean` (`ARR-2026-70DP5EWSMA89KT1Y`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Levi Laplacians and Diameter-4 Distance Matrices of Affine Planes and Asymmetric 2-Designs", AIRR.SCIENCE record ARR-2026-70DP5EWSMA89KT1Y, https://airr.science/papers/ARR-2026-70DP5EWSMA89KT1Y/ — src/lean/AffinePlaneBIBDSNFCore.lean#L64-L71

theorem F138AffinePlaneBIBDSNF.distance_a2_charpoly (q lam : Int) :
    (lam + 2) * (lam + 4) - 4 * q = lam * lam + 6 * lam - 4 * (q - 2) := by sorry
