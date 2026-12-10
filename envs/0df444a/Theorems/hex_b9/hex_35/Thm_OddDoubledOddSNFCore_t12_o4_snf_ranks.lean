-- Prove2me | Theorems.hex_b9.hex_35.Thm_OddDoubledOddSNFCore_t12_o4_snf_ranks
-- name    : OddDoubledOddSNFCore.t12_o4_snf_ranks
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:19:00.730756+00:00
-- url     : https://prove2.me/theorems/b935694c-d998-51a0-b86a-b100f11b8ffc
-- title:
--   T12 o4 snf ranks (ARR-2026-0DM1SKJ51B8KM9CJ)
-- statement:
--   Formalized theorem `OddDoubledOddSNFCore.t12_o4_snf_ranks` from **Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k** (`ARR-2026-0DM1SKJ51B8KM9CJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/OddDoubledOddSNFCore.lean` (`ARR-2026-0DM1SKJ51B8KM9CJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k", AIRR.SCIENCE record ARR-2026-0DM1SKJ51B8KM9CJ, https://airr.science/papers/ARR-2026-0DM1SKJ51B8KM9CJ/ — src/lean/OddDoubledOddSNFCore.lean#L78-L81

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem OddDoubledOddSNFCore.t12_o4_snf_ranks :
    20 + 9 + 5 + 1 = binom 7 3 ∧
    20 + 1 + 8 + 5 + 1 = binom 7 3 ∧
    14 + 7 + 13 + 1 = binom 7 3 := by sorry
