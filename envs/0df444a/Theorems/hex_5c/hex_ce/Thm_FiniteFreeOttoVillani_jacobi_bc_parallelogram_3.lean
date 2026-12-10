-- Prove2me | Theorems.hex_5c.hex_ce.Thm_FiniteFreeOttoVillani_jacobi_bc_parallelogram_3
-- name    : FiniteFreeOttoVillani.jacobi_bc_parallelogram_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:55:05.567403+00:00
-- url     : https://prove2.me/theorems/5cce602e-ca26-51e5-845d-18ed5ba31e20
-- title:
--   Jacobi bc parallelogram 3: (11) Exact Jacobi BC_d parallelogram identity (d = 3):
-- statement:
--   (11) Exact Jacobi BC_d parallelogram identity (d = 3):
--       sum_{1<=i<j<=3} ((v_j - v_i)^2 + (v_j + v_i)^2) = 2 * (3 - 1) * (v1^2 + v2^2 + v3^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.jacobi_bc_parallelogram_3` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L156-L168

theorem FiniteFreeOttoVillani.jacobi_bc_parallelogram_3 (v1 v2 v3 : Int) :
    ((v2 - v1) * (v2 - v1) + (v2 + v1) * (v2 + v1))
      + ((v3 - v1) * (v3 - v1) + (v3 + v1) * (v3 + v1))
      + ((v3 - v2) * (v3 - v2) + (v3 + v2) * (v3 + v2))
      = 4 * (v1 * v1 + v2 * v2 + v3 * v3) := by sorry
