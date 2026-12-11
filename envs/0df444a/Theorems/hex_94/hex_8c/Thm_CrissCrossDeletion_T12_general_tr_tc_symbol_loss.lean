-- Prove2me | Theorems.hex_94.hex_8c.Thm_CrissCrossDeletion_T12_general_tr_tc_symbol_loss
-- name    : CrissCrossDeletion.T12_general_tr_tc_symbol_loss
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:27:18.708503+00:00
-- url     : https://prove2.me/theorems/948cdbdd-f51b-5640-9d15-1175d6b977ae
-- title:
--   T12 general tr tc symbol loss: T12: Exact (t_r, t_c)-Criss-Cross Symbol-Loss Formula
-- statement:
--   T12: Exact (t_r, t_c)-Criss-Cross Symbol-Loss Formula.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CrissCrossDeletion.T12_general_tr_tc_symbol_loss` from `src/lean/CrissCrossDeletionCert.lean` (`ARR-2026-23YD479AX282PBTJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact Indel-Pair Deduplication", AIRR.SCIENCE record ARR-2026-23YD479AX282PBTJ, https://airr.science/papers/ARR-2026-23YD479AX282PBTJ/ (DOI: 10.5281/zenodo.24641992) — src/lean/CrissCrossDeletionCert.lean#L234-L247

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem CrissCrossDeletion.T12_general_tr_tc_symbol_loss (m n tr tc : Nat) (hr : tr ≤ m) (hc : tc ≤ n) :
    m * n + tr * tc = (m - tr) * (n - tc) + tr * n + tc * m := by sorry
