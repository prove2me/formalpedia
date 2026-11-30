-- Prove2me | Theorems.hex_c8.hex_b8.Thm_GlobalTheory_StrictAntiAddLe_add_le_of_strictAnti
-- name    : GlobalTheory.StrictAntiAddLe.add_le_of_strictAnti
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:13:56.150392+00:00
-- url     : https://prove2.me/theorems/c8b87793-d038-55ab-80e8-e6694f4098db
-- title:
--   Strict Anti Add Le: add le of strict Anti
-- statement:
--   The Strict Anti Add Le construction uses the add le of strict Anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AddLeOfStrictAnti.lean#L5-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AddLeOfStrictAnti.lean#L5-L24

import Mathlib
import Definitions.hex_96.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AddLeOfStrictAnti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.StrictAntiAddLe

theorem GlobalTheory.StrictAntiAddLe.add_le_of_strictAnti : ∀ {m : ℕ} {s : Fin m → ℕ}, StrictAnti s →
    ∀ (k : ℕ) (i j : Fin m), (↑j : ℕ) = (↑i : ℕ) + k → s j + k ≤ s i := by sorry
