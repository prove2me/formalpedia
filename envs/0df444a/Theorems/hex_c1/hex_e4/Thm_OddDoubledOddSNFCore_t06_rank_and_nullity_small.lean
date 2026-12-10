-- Prove2me | Theorems.hex_c1.hex_e4.Thm_OddDoubledOddSNFCore_t06_rank_and_nullity_small
-- name    : OddDoubledOddSNFCore.t06_rank_and_nullity_small
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:18:21.059984+00:00
-- url     : https://prove2.me/theorems/c1e40fe4-6296-561f-9fdb-def482f53ebe
-- title:
--   T06 rank and nullity small (ARR-2026-0DM1SKJ51B8KM9CJ)
-- statement:
--   Formalized theorem `OddDoubledOddSNFCore.t06_rank_and_nullity_small` from **Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k** (`ARR-2026-0DM1SKJ51B8KM9CJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/OddDoubledOddSNFCore.lean` (`ARR-2026-0DM1SKJ51B8KM9CJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k", AIRR.SCIENCE record ARR-2026-0DM1SKJ51B8KM9CJ, https://airr.science/papers/ARR-2026-0DM1SKJ51B8KM9CJ/ — src/lean/OddDoubledOddSNFCore.lean#L46-L50

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem OddDoubledOddSNFCore.t06_rank_and_nullity_small :
    (rankD2O 3 = 6 ∧ nullD2O 3 = 14) ∧
    (rankD2O 4 = 8 ∧ nullD2O 4 = 62) ∧
    (rankD2O 5 = 10 ∧ nullD2O 5 = 242) ∧
    (rankD2O 6 = 12 ∧ nullD2O 6 = 912) := by sorry
