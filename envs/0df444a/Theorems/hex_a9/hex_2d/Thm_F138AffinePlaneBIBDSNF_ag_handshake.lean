-- Prove2me | Theorems.hex_a9.hex_2d.Thm_F138AffinePlaneBIBDSNF_ag_handshake
-- name    : F138AffinePlaneBIBDSNF.ag_handshake
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:26:55.816546+00:00
-- url     : https://prove2.me/theorems/a92de592-aaef-5801-8849-dc3a0e07aff6
-- title:
--   Ag handshake: 1. BIBD handshake equation v * r = b * k specialized to AG(2,q)
-- statement:
--   1. BIBD handshake equation v * r = b * k specialized to AG(2,q).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F138AffinePlaneBIBDSNF.ag_handshake` from `src/lean/AffinePlaneBIBDSNFCore.lean` (`ARR-2026-70DP5EWSMA89KT1Y`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Levi Laplacians and Diameter-4 Distance Matrices of Affine Planes and Asymmetric 2-Designs", AIRR.SCIENCE record ARR-2026-70DP5EWSMA89KT1Y, https://airr.science/papers/ARR-2026-70DP5EWSMA89KT1Y/ — src/lean/AffinePlaneBIBDSNFCore.lean#L10-L15

theorem F138AffinePlaneBIBDSNF.ag_handshake (q : Int) :
    (q * q) * (q + 1) = (q * q + q) * q := by sorry
