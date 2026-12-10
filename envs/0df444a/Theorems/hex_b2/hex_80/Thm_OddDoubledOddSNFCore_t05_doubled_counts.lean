-- Prove2me | Theorems.hex_b2.hex_80.Thm_OddDoubledOddSNFCore_t05_doubled_counts
-- name    : OddDoubledOddSNFCore.t05_doubled_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:18:10.637294+00:00
-- url     : https://prove2.me/theorems/b2802006-1ebf-5a3d-9932-639816dde485
-- title:
--   T05 doubled counts (ARR-2026-0DM1SKJ51B8KM9CJ)
-- statement:
--   Formalized theorem `OddDoubledOddSNFCore.t05_doubled_counts` from **Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k** (`ARR-2026-0DM1SKJ51B8KM9CJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/OddDoubledOddSNFCore.lean` (`ARR-2026-0DM1SKJ51B8KM9CJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k", AIRR.SCIENCE record ARR-2026-0DM1SKJ51B8KM9CJ, https://airr.science/papers/ARR-2026-0DM1SKJ51B8KM9CJ/ — src/lean/OddDoubledOddSNFCore.lean#L40-L44

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem OddDoubledOddSNFCore.t05_doubled_counts :
    doubledVertexCount 3 = 20 ∧
    doubledVertexCount 4 = 70 ∧
    doubledVertexCount 5 = 252 ∧
    doubledVertexCount 6 = 924 := by sorry
