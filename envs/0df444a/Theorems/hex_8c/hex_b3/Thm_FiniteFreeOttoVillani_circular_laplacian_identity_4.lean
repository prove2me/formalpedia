-- Prove2me | Theorems.hex_8c.hex_b3.Thm_FiniteFreeOttoVillani_circular_laplacian_identity_4
-- name    : FiniteFreeOttoVillani.circular_laplacian_identity_4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:54:58.87759+00:00
-- url     : https://prove2.me/theorems/8cb3e875-7824-5656-be9f-6c9e384ef5be
-- title:
--   Circular laplacian identity 4: (7) Complete-graph Laplacian identity for d = 4 (Circular Unitary curvature kappa_T = d/4):
-- statement:
--   (7) Complete-graph Laplacian identity for d = 4 (Circular Unitary curvature kappa_T = d/4):
--       sum_{1<=i<j<=4} (vi - vj)^2 = 4 sum vi^2 - (sum vi)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.circular_laplacian_identity_4` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L102-L117

theorem FiniteFreeOttoVillani.circular_laplacian_identity_4 (v1 v2 v3 v4 : Int) :
    (v1 - v2) * (v1 - v2) + (v1 - v3) * (v1 - v3) + (v1 - v4) * (v1 - v4)
      + (v2 - v3) * (v2 - v3) + (v2 - v4) * (v2 - v4) + (v3 - v4) * (v3 - v4)
      = 4 * (v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4)
        - (v1 + v2 + v3 + v4) * (v1 + v2 + v3 + v4) := by sorry
