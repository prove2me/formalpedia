-- Prove2me | Theorems.hex_62.hex_95.Thm_YangMillsClassGapCore_su2_gap_three_quarters_unique
-- name    : YangMillsClassGapCore.su2_gap_three_quarters_unique
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:29:47.228462+00:00
-- url     : https://prove2.me/theorems/62956172-457c-504a-87e6-075c2dc2b6b5
-- title:
--   Su2 gap three quarters unique: Sharp SU(2) gap (Corollary 5.3): for all `n ≥ 1`, `4 c_n ≥ 3` (i.e. `c_n ≥ 3/4`),
-- statement:
--   Sharp SU(2) gap (Corollary 5.3): for all `n ≥ 1`, `4 c_n ≥ 3` (i.e. `c_n ≥ 3/4`),
--   with equality if and only if `n = 1` (the fundamental representation `j = 1/2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.su2_gap_three_quarters_unique` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L361-L382

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.su2_gap_three_quarters_unique (n : Nat) (hn : 1 ≤ n) :
    3 ≤ su2Casimir4 n ∧ (su2Casimir4 n = 3 ↔ n = 1) := by sorry
