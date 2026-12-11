-- Prove2me | Theorems.hex_d5.hex_c8.Thm_LrsStructureRecovery_T11_sum_rank_singleton_msrd
-- name    : LrsStructureRecovery.T11_sum_rank_singleton_msrd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:11:39.04154+00:00
-- url     : https://prove2.me/theorems/d5c84dda-cb56-5bf1-a0f1-2286738ad134
-- title:
--   T11 sum rank singleton msrd: T11: Exact Sum-Rank Singleton Bound & MSRD Positivity:
-- statement:
--   T11: Exact Sum-Rank Singleton Bound & MSRD Positivity:
--       for 1 <= k <= n, d_sr = n - k + 1 >= 1 and d_sr + k = n + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LrsStructureRecovery.T11_sum_rank_singleton_msrd` from `src/lean/LrsStructureRecoveryCert.lean` (`ARR-2026-4YX2XNQ4V782EB3N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for Linearized Reed-Solomon Cod", AIRR.SCIENCE record ARR-2026-4YX2XNQ4V782EB3N, https://airr.science/papers/ARR-2026-4YX2XNQ4V782EB3N/ (DOI: 10.5281/zenodo.24651630) — src/lean/LrsStructureRecoveryCert.lean#L170-L174

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem LrsStructureRecovery.T11_sum_rank_singleton_msrd (n k : Nat) (hkn : k ≤ n) :
    n - k + 1 + k = n + 1 ∧ 1 ≤ n - k + 1 := by sorry
