-- Prove2me | Theorems.hex_7c.hex_a3.Thm_F138AffinePlaneBIBDSNF_distance_two_exponent
-- name    : F138AffinePlaneBIBDSNF.distance_two_exponent
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:28:08.839379+00:00
-- url     : https://prove2.me/theorems/7ca3b9cd-931f-5955-93c1-0b24a942af12
-- title:
--   Distance two exponent: 13. Combined signed determinant exponent on power of 2: 2*(q^2-1) + q = 2*q^2 + q - 2
-- statement:
--   13. Combined signed determinant exponent on power of 2: 2*(q^2-1) + q = 2*q^2 + q - 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F138AffinePlaneBIBDSNF.distance_two_exponent` from `src/lean/AffinePlaneBIBDSNFCore.lean` (`ARR-2026-70DP5EWSMA89KT1Y`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Levi Laplacians and Diameter-4 Distance Matrices of Affine Planes and Asymmetric 2-Designs", AIRR.SCIENCE record ARR-2026-70DP5EWSMA89KT1Y, https://airr.science/papers/ARR-2026-70DP5EWSMA89KT1Y/ — src/lean/AffinePlaneBIBDSNFCore.lean#L142-L145

theorem F138AffinePlaneBIBDSNF.distance_two_exponent (q : Int) :
    2 * (q * q - 1) + q = 2 * (q * q) + q - 2 := by sorry
