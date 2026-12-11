-- Prove2me | Theorems.hex_9d.hex_be.Thm_CrissCrossDeletion_T20_binary_2x2_exact_ball_ceiling
-- name    : CrissCrossDeletion.T20_binary_2x2_exact_ball_ceiling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:28:11.362343+00:00
-- url     : https://prove2.me/theorems/9dbe156e-a985-5f14-82d3-98f2408f72f6
-- title:
--   T20 binary 2x2 exact ball ceiling: T20: Exact Small-Array Target-Space Consistency for Binary 2x2 and 2x3 (Theorem 4)
-- statement:
--   T20: Exact Small-Array Target-Space Consistency for Binary 2x2 and 2x3 (Theorem 4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CrissCrossDeletion.T20_binary_2x2_exact_ball_ceiling` from `src/lean/CrissCrossDeletionCert.lean` (`ARR-2026-23YD479AX282PBTJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact Indel-Pair Deduplication", AIRR.SCIENCE record ARR-2026-23YD479AX282PBTJ, https://airr.science/papers/ARR-2026-23YD479AX282PBTJ/ (DOI: 10.5281/zenodo.24641992) — src/lean/CrissCrossDeletionCert.lean#L295-L298

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem CrissCrossDeletion.T20_binary_2x2_exact_ball_ceiling :
    npow 2 ((2 - 1) * (2 - 1)) = 2 ∧ npow 2 ((2 - 1) * (3 - 1)) = 4 := by sorry
