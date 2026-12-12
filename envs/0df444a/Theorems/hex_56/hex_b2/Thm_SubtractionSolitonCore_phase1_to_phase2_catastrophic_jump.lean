-- Prove2me | Theorems.hex_56.hex_b2.Thm_SubtractionSolitonCore_phase1_to_phase2_catastrophic_jump
-- name    : SubtractionSolitonCore.phase1_to_phase2_catastrophic_jump
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:51:10.811072+00:00
-- url     : https://prove2.me/theorems/56b257e6-932c-55e7-97b3-d05dafa97755
-- title:
--   Phase1 to phase2 catastrophic jump: Theorem 10 (Exact Phase II Period & Catastrophic Jump Identities):
-- statement:
--   Theorem 10 (Exact Phase II Period & Catastrophic Jump Identities):
--       At `m = k + 1`, `b + c = (k + 2)(2k - 1)`, while at `m = k`,
--       the period is `2k - 1` and the preperiod strictly exceeds `(k² - 2)(2k - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.phase1_to_phase2_catastrophic_jump` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L502-L514

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.phase1_to_phase2_catastrophic_jump (k : Int) (hk : 3 ≤ k) :
    let b := 2 * k
    let c2 := (k + 1) * (2 * k - 1) - 1
    b + c2 = (k + 2) * (2 * k - 1) ∧
    (k * k - 2) * (2 * k - 1) < phase1PreperiodP k 0 k := by sorry
