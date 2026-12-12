-- Prove2me | Theorems.hex_71.hex_02.Thm_SubtractionSolitonCore_sg2Even_step
-- name    : SubtractionSolitonCore.sg2Even_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:50:15.894593+00:00
-- url     : https://prove2.me/theorems/7102d74b-9d46-56fe-b623-e5122f31f1fe
-- title:
--   Sg2 Even step: Auxiliary lemma: `sg2Even k` satisfies the exact `{1, 2k}` recurrence at every `n ≥ 1`
-- statement:
--   Auxiliary lemma: `sg2Even k` satisfies the exact `{1, 2k}` recurrence at every `n ≥ 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.sg2Even_step` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L108-L201

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.sg2Even_step (k n : Nat) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    sg2Even k n = mex2 (sg2Even k (n - 1)) (if 2 * k ≤ n then sg2Even k (n - 2 * k) else 99) := by sorry
