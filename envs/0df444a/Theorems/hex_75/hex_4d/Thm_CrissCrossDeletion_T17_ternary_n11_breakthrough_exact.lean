-- Prove2me | Theorems.hex_75.hex_4d.Thm_CrissCrossDeletion_T17_ternary_n11_breakthrough_exact
-- name    : CrissCrossDeletion.T17_ternary_n11_breakthrough_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:27:53.617436+00:00
-- url     : https://prove2.me/theorems/754d038d-a16c-597f-a34e-aca5b8990dfd
-- title:
--   T17 ternary n11 breakthrough exact: T17: Exact Ternary q = 3, n = 11 Breakthrough Certification (C10, s = 6, beating LSG n >= 15)
-- statement:
--   T17: Exact Ternary q = 3, n = 11 Breakthrough Certification (C10, s = 6, beating LSG n >= 15).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CrissCrossDeletion.T17_ternary_n11_breakthrough_exact` from `src/lean/CrissCrossDeletionCert.lean` (`ARR-2026-23YD479AX282PBTJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact Indel-Pair Deduplication", AIRR.SCIENCE record ARR-2026-23YD479AX282PBTJ, https://airr.science/papers/ARR-2026-23YD479AX282PBTJ/ (DOI: 10.5281/zenodo.24641992) — src/lean/CrissCrossDeletionCert.lean#L277-L281

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem CrissCrossDeletion.T17_ternary_n11_breakthrough_exact :
    115 * (2 * 9 * (10 * 10 * 4 + 5)) * 5 < 6 * npow 3 11 * 4 ∧
    2 * 9 * (10 * 10 * 10) * 12 > 10 * npow 3 9 := by sorry
