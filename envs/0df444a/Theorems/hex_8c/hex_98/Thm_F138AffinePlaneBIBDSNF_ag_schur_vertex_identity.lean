-- Prove2me | Theorems.hex_8c.hex_98.Thm_F138AffinePlaneBIBDSNF_ag_schur_vertex_identity
-- name    : F138AffinePlaneBIBDSNF.ag_schur_vertex_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:27:02.419641+00:00
-- url     : https://prove2.me/theorems/8c98494f-3066-5597-a09a-2a488bedc40a
-- title:
--   Ag schur vertex identity: 2. Affine-plane block excess identity r * k - r + 1 = q^2 = v
-- statement:
--   2. Affine-plane block excess identity r * k - r + 1 = q^2 = v.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F138AffinePlaneBIBDSNF.ag_schur_vertex_identity` from `src/lean/AffinePlaneBIBDSNFCore.lean` (`ARR-2026-70DP5EWSMA89KT1Y`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Levi Laplacians and Diameter-4 Distance Matrices of Affine Planes and Asymmetric 2-Designs", AIRR.SCIENCE record ARR-2026-70DP5EWSMA89KT1Y, https://airr.science/papers/ARR-2026-70DP5EWSMA89KT1Y/ — src/lean/AffinePlaneBIBDSNFCore.lean#L17-L21

theorem F138AffinePlaneBIBDSNF.ag_schur_vertex_identity (q : Int) :
    (q + 1) * q - (q + 1) + 1 = q * q := by sorry
