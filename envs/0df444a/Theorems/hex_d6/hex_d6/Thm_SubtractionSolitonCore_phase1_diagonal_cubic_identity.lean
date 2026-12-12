-- Prove2me | Theorems.hex_d6.hex_d6.Thm_SubtractionSolitonCore_phase1_diagonal_cubic_identity
-- name    : SubtractionSolitonCore.phase1_diagonal_cubic_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:50:42.402306+00:00
-- url     : https://prove2.me/theorems/d6d628f5-958f-5044-b221-f42df88fd620
-- title:
--   Phase1 diagonal cubic identity: Theorem 8 (Exact Diagonal Cubic Formula at `q = 0, r = k`):
-- statement:
--   Theorem 8 (Exact Diagonal Cubic Formula at `q = 0, r = k`):
--       Along the critical boundary `m = k` (`c = 2k² - k - 1`),
--       `q_P = 2k³ - k² - 2k - 2` and `q_G = 2k³ - k² - 2k - 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.phase1_diagonal_cubic_identity` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L363-L377

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.phase1_diagonal_cubic_identity (k : Int) :
    phase1PreperiodP k 0 k = 2 * k * k * k - k * k - 2 * k - 2 ∧
    k * (2 * k - 1) - 1 = 2 * k * k - k - 1 := by sorry
