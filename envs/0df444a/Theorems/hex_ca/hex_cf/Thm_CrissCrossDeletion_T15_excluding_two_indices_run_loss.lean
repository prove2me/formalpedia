-- Prove2me | Theorems.hex_ca.hex_cf.Thm_CrissCrossDeletion_T15_excluding_two_indices_run_loss
-- name    : CrissCrossDeletion.T15_excluding_two_indices_run_loss
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:27:41.229588+00:00
-- url     : https://prove2.me/theorems/cacf0eae-d496-55c3-93e5-b7a8a7edf11a
-- title:
--   T15 excluding two indices run loss: T15: Exact Run-Exclusion Implication for Tier C_2b
-- statement:
--   T15: Exact Run-Exclusion Implication for Tier C_2b.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CrissCrossDeletion.T15_excluding_two_indices_run_loss` from `src/lean/CrissCrossDeletionCert.lean` (`ARR-2026-23YD479AX282PBTJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact Indel-Pair Deduplication", AIRR.SCIENCE record ARR-2026-23YD479AX282PBTJ, https://airr.science/papers/ARR-2026-23YD479AX282PBTJ/ (DOI: 10.5281/zenodo.24641992) — src/lean/CrissCrossDeletionCert.lean#L266-L269

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem CrissCrossDeletion.T15_excluding_two_indices_run_loss (r s : Nat) (hBound : r - 2 ≤ s - 1) (hs : 1 ≤ s) :
    r ≤ s + 1 := by sorry
