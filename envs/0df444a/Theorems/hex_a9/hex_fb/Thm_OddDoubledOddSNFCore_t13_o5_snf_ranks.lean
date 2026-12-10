-- Prove2me | Theorems.hex_a9.hex_fb.Thm_OddDoubledOddSNFCore_t13_o5_snf_ranks
-- name    : OddDoubledOddSNFCore.t13_o5_snf_ranks
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:19:10.587469+00:00
-- url     : https://prove2.me/theorems/a9fb4824-4b14-548a-a8f4-3804303a69fc
-- title:
--   T13 o5 snf ranks (ARR-2026-0DM1SKJ51B8KM9CJ)
-- statement:
--   Formalized theorem `OddDoubledOddSNFCore.t13_o5_snf_ranks` from **Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k** (`ARR-2026-0DM1SKJ51B8KM9CJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/OddDoubledOddSNFCore.lean` (`ARR-2026-0DM1SKJ51B8KM9CJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k", AIRR.SCIENCE record ARR-2026-0DM1SKJ51B8KM9CJ, https://airr.science/papers/ARR-2026-0DM1SKJ51B8KM9CJ/ — src/lean/OddDoubledOddSNFCore.lean#L83-L86

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem OddDoubledOddSNFCore.t13_o5_snf_ranks :
    70 + 29 + 19 + 7 + 1 = binom 9 4 ∧
    78 + 5 + 16 + 19 + 7 + 1 = binom 9 4 ∧
    83 + 7 + 9 + 18 + 1 + 8 = binom 9 4 := by sorry
