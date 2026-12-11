-- Prove2me | Theorems.hex_a0.hex_d8.Thm_LrsStructureRecovery_T04_overbeck_lrs_strict_defect
-- name    : LrsStructureRecovery.T04_overbeck_lrs_strict_defect
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:10:43.934748+00:00
-- url     : https://prove2.me/theorems/a0d8bca4-d00e-5137-a0b3-f608dc1d9d75
-- title:
--   T04 overbeck lrs strict defect: T04: Exact Overbeck-LRS Strict Positivity Criterion:
-- statement:
--   T04: Exact Overbeck-LRS Strict Positivity Criterion:
--       the LRS Overbeck defect (t + 1 - ell)*(k - ell) is strictly positive iff t >= ell and k > ell.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LrsStructureRecovery.T04_overbeck_lrs_strict_defect` from `src/lean/LrsStructureRecoveryCert.lean` (`ARR-2026-4YX2XNQ4V782EB3N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for Linearized Reed-Solomon Cod", AIRR.SCIENCE record ARR-2026-4YX2XNQ4V782EB3N, https://airr.science/papers/ARR-2026-4YX2XNQ4V782EB3N/ (DOI: 10.5281/zenodo.24651630) — src/lean/LrsStructureRecoveryCert.lean#L94-L100

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem LrsStructureRecovery.T04_overbeck_lrs_strict_defect (ell k t : Nat) (ht : ell ≤ t) (hk : ell < k) :
    0 < (t + 1 - ell) * (k - ell) := by sorry
