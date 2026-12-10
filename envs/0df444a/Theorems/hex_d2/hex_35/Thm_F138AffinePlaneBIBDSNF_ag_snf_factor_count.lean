-- Prove2me | Theorems.hex_d2.hex_35.Thm_F138AffinePlaneBIBDSNF_ag_snf_factor_count
-- name    : F138AffinePlaneBIBDSNF.ag_snf_factor_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:27:14.687705+00:00
-- url     : https://prove2.me/theorems/d235aa98-ea5a-5472-8d06-76588a2f568b
-- title:
--   Ag snf factor count: 4. Total vertex count of AG(2,q) Levi graph matches exact SNF factor count decomposition
-- statement:
--   4. Total vertex count of AG(2,q) Levi graph matches exact SNF factor count decomposition.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F138AffinePlaneBIBDSNF.ag_snf_factor_count` from `src/lean/AffinePlaneBIBDSNFCore.lean` (`ARR-2026-70DP5EWSMA89KT1Y`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Levi Laplacians and Diameter-4 Distance Matrices of Affine Planes and Asymmetric 2-Designs", AIRR.SCIENCE record ARR-2026-70DP5EWSMA89KT1Y, https://airr.science/papers/ARR-2026-70DP5EWSMA89KT1Y/ — src/lean/AffinePlaneBIBDSNFCore.lean#L31-L34

theorem F138AffinePlaneBIBDSNF.ag_snf_factor_count (q : Int) :
    (q * q + q) + 1 + (q * q - q - 2) + q + 1 = 2 * (q * q) + q := by sorry
