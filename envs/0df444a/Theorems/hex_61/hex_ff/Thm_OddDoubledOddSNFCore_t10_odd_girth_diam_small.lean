-- Prove2me | Theorems.hex_61.hex_ff.Thm_OddDoubledOddSNFCore_t10_odd_girth_diam_small
-- name    : OddDoubledOddSNFCore.t10_odd_girth_diam_small
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:18:46.58332+00:00
-- url     : https://prove2.me/theorems/61fff4ed-8699-5e49-9e1b-901a67c835a3
-- title:
--   T10 odd girth diam small (ARR-2026-0DM1SKJ51B8KM9CJ)
-- statement:
--   Formalized theorem `OddDoubledOddSNFCore.t10_odd_girth_diam_small` from **Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k** (`ARR-2026-0DM1SKJ51B8KM9CJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/OddDoubledOddSNFCore.lean` (`ARR-2026-0DM1SKJ51B8KM9CJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k", AIRR.SCIENCE record ARR-2026-0DM1SKJ51B8KM9CJ, https://airr.science/papers/ARR-2026-0DM1SKJ51B8KM9CJ/ — src/lean/OddDoubledOddSNFCore.lean#L68-L71

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem OddDoubledOddSNFCore.t10_odd_girth_diam_small :
    (oddDegree 3 = 3 ∧ 2 * 3 - 1 = 5) ∧
    (oddDegree 4 = 4 ∧ 2 * 4 - 1 = 7) ∧
    (oddDegree 5 = 5 ∧ 2 * 5 - 1 = 9) := by sorry
