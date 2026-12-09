-- Prove2me | Theorems.hex_84.hex_6f.Thm_YangMillsClassGapCore_sumS3_const_mul
-- name    : YangMillsClassGapCore.sumS3_const_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:28:54.274573+00:00
-- url     : https://prove2.me/theorems/846fc9ea-adf3-53de-8820-0a2e1d0a7d07
-- title:
--   Sum S3 const mul (ARR-2026-7D2BBEC8MJ8BM80S)
-- statement:
--   Formalized theorem `YangMillsClassGapCore.sumS3_const_mul` from **Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills** (`ARR-2026-7D2BBEC8MJ8BM80S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L604-L608

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.sumS3_const_mul (c : Int) (f : S3 → Int) :
    sumS3 (fun u => c * f u) = c * sumS3 f := by sorry
