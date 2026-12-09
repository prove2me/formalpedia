-- Prove2me | Theorems.hex_70.hex_1b.Thm_YangMillsClassGapCore_s3_nonabelian
-- name    : YangMillsClassGapCore.s3_nonabelian
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:28:12.190269+00:00
-- url     : https://prove2.me/theorems/701b6c34-9741-5005-a5e0-c4e18e2dea64
-- title:
--   S3 nonabelian: Witness that `S_3` is genuinely non-abelian
-- statement:
--   Witness that `S_3` is genuinely non-abelian.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.s3_nonabelian` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L527-L529

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.s3_nonabelian : s3Mul .r .s ≠ s3Mul .s .r := by sorry
