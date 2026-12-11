-- Prove2me | Theorems.hex_80.hex_7a.Thm_CrissCrossDeletion_T02_deleteAt_length
-- name    : CrissCrossDeletion.T02_deleteAt_length
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:26:00.371817+00:00
-- url     : https://prove2.me/theorems/807ae1c0-0425-5208-bfda-e0ba93b9b289
-- title:
--   T02 delete At length: T02: Exact length drop under single deletion
-- statement:
--   T02: Exact length drop under single deletion.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CrissCrossDeletion.T02_deleteAt_length` from `src/lean/CrissCrossDeletionCert.lean` (`ARR-2026-23YD479AX282PBTJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact Indel-Pair Deduplication", AIRR.SCIENCE record ARR-2026-23YD479AX282PBTJ, https://airr.science/papers/ARR-2026-23YD479AX282PBTJ/ (DOI: 10.5281/zenodo.24641992) — src/lean/CrissCrossDeletionCert.lean#L83-L94

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem CrissCrossDeletion.T02_deleteAt_length (k : Nat) (w : List Nat) (hk : k < w.length) :
    (deleteAt k w).length + 1 = w.length := by sorry
