-- Prove2me | Theorems.hex_51.hex_4f.Thm_LrsStructureRecovery_T08_low_rate_non_saturation
-- name    : LrsStructureRecovery.T08_low_rate_non_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:11:18.721098+00:00
-- url     : https://prove2.me/theorems/514f6c8e-0a26-5896-8d1f-34e95f1863e1
-- title:
--   T08 low rate non saturation: T08: Exact Low-Rate Non-Saturation Condition at t = ell:
-- statement:
--   T08: Exact Low-Rate Non-Saturation Condition at t = ell:
--       direct Overbeck-LRS distinguishes at t = ell without hitting ambient length n iff ell*(k + 1) < n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LrsStructureRecovery.T08_low_rate_non_saturation` from `src/lean/LrsStructureRecoveryCert.lean` (`ARR-2026-4YX2XNQ4V782EB3N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for Linearized Reed-Solomon Cod", AIRR.SCIENCE record ARR-2026-4YX2XNQ4V782EB3N, https://airr.science/papers/ARR-2026-4YX2XNQ4V782EB3N/ (DOI: 10.5281/zenodo.24651630) — src/lean/LrsStructureRecoveryCert.lean#L133-L143

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem LrsStructureRecovery.T08_low_rate_non_saturation (n ell k : Nat)
    (hns : ell * (k + 1) < n) (hk : ell < k) :
    ell * k + ell < n ∧ ell * k + ell < (ell + 1) * k := by sorry
