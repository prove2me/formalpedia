-- Prove2me | Theorems.hex_7c.hex_eb.Thm_SubtractionSolitonCore_diff_sq_2k
-- name    : SubtractionSolitonCore.diff_sq_2k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:50:30.516282+00:00
-- url     : https://prove2.me/theorems/7ceb06e9-304c-5467-8494-dba208206df5
-- title:
--   Diff sq 2k: Private helper for `(2k + 1)(2k - 1) = 4k² - 1`
-- statement:
--   Private helper for `(2k + 1)(2k - 1) = 4k² - 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.diff_sq_2k` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L331-L337

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.diff_sq_2k (k : Int) : (2 * k + 1) * (2 * k - 1) = 4 * k * k - 1 := by sorry
