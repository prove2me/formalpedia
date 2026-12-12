-- Prove2me | Theorems.hex_a7.hex_73.Thm_SubtractionSolitonCore_validSg3Prefix_sound
-- name    : SubtractionSolitonCore.validSg3Prefix_sound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:52:05.886539+00:00
-- url     : https://prove2.me/theorems/a7735d1b-f2de-53ca-b041-66482aff17fc
-- title:
--   Valid Sg3 Prefix sound: Theorem 13 (Certificate Soundness for Exact `sg3` Tables):
-- statement:
--   Theorem 13 (Certificate Soundness for Exact `sg3` Tables):
--       Whenever `validSg3Prefix b c tab M = true`, the literal table `tab` agrees identically
--       with the mathematical Sprague-Grundy function `sg3 b c n` for every `0 ≤ n < M`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.validSg3Prefix_sound` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L580-L627

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.validSg3Prefix_sound (b c : Nat) (tab : List Nat) (M : Nat)
    (h : validSg3Prefix b c tab M = true) :
    ∀ n, n < M → tab.getD n 99 = sg3 b c n := by sorry
