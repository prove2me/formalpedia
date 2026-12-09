-- Prove2me | Theorems.hex_78.hex_69.Thm_YangMillsClassGapCore_su2Casimir4_early_values
-- name    : YangMillsClassGapCore.su2Casimir4_early_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:27:27.418615+00:00
-- url     : https://prove2.me/theorems/786935a7-f3d6-521f-9665-29aaf7309c29
-- title:
--   Su2 Casimir4 early values (ARR-2026-7D2BBEC8MJ8BM80S)
-- statement:
--   Formalized theorem `YangMillsClassGapCore.su2Casimir4_early_values` from **Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills** (`ARR-2026-7D2BBEC8MJ8BM80S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L349-L351

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.su2Casimir4_early_values :
    su2Casimir4 0 = 0 ∧ su2Casimir4 1 = 3 ∧ su2Casimir4 2 = 8 ∧ su2Casimir4 3 = 15 := by sorry
