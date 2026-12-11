-- Prove2me | Theorems.hex_89.hex_21.Thm_LrsStructureRecovery_T10_shortening_strict_rate_drop
-- name    : LrsStructureRecovery.T10_shortening_strict_rate_drop
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:11:30.466178+00:00
-- url     : https://prove2.me/theorems/89217e56-7483-591d-9ce6-7e72b0d7520c
-- title:
--   T10 shortening strict rate drop: T10: Exact Shortening Dimension Drop & Rate Reduction:
-- statement:
--   T10: Exact Shortening Dimension Drop & Rate Reduction:
--       shortening an [n, k] code by s < k columns gives [n - s, k - s] with strictly lower rate
--       (k - s) * n < k * (n - s) whenever 0 < s and k < n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LrsStructureRecovery.T10_shortening_strict_rate_drop` from `src/lean/LrsStructureRecoveryCert.lean` (`ARR-2026-4YX2XNQ4V782EB3N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for Linearized Reed-Solomon Cod", AIRR.SCIENCE record ARR-2026-4YX2XNQ4V782EB3N, https://airr.science/papers/ARR-2026-4YX2XNQ4V782EB3N/ (DOI: 10.5281/zenodo.24651630) — src/lean/LrsStructureRecoveryCert.lean#L152-L168

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem LrsStructureRecovery.T10_shortening_strict_rate_drop (n k s : Nat) (hs : 0 < s) (hsk : s < k) (hkn : k < n) :
    (k - s) * n < k * (n - s) := by sorry
