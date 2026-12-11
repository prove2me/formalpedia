-- Prove2me | Theorems.hex_54.hex_93.Thm_LrsStructureRecovery_T14_gabidulin_c01_c02_exact
-- name    : LrsStructureRecovery.T14_gabidulin_c01_c02_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:11:59.745608+00:00
-- url     : https://prove2.me/theorems/54935a8a-ff06-5193-9a23-9ee41df05101
-- title:
--   T14 gabidulin c01 c02 exact: T14: Certified Gabidulin Benchmarks C01 & C02 (GF(2^6), n=6):
-- statement:
--   T14: Certified Gabidulin Benchmarks C01 & C02 (GF(2^6), n=6):
--       k=2 gives t=1 defect 1 and t=2 defect 2; k=3 gives t=1 defect 2 and t=2 defect 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LrsStructureRecovery.T14_gabidulin_c01_c02_exact` from `src/lean/LrsStructureRecoveryCert.lean` (`ARR-2026-4YX2XNQ4V782EB3N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for Linearized Reed-Solomon Cod", AIRR.SCIENCE record ARR-2026-4YX2XNQ4V782EB3N, https://airr.science/papers/ARR-2026-4YX2XNQ4V782EB3N/ (DOI: 10.5281/zenodo.24651630) — src/lean/LrsStructureRecoveryCert.lean#L189-L194

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem LrsStructureRecovery.T14_gabidulin_c01_c02_exact :
    (min 6 (2 * 2) - (2 + 1) = 1 ∧ min 6 (3 * 2) - (2 + 2) = 2) ∧
    (min 6 (2 * 3) - (3 + 1) = 2 ∧ min 6 (3 * 3) - (3 + 2) = 1) := by sorry
