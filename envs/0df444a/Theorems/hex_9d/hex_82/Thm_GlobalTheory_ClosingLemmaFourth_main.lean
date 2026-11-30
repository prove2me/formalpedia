-- Prove2me | Theorems.hex_9d.hex_82.Thm_GlobalTheory_ClosingLemmaFourth_main
-- name    : GlobalTheory.ClosingLemmaFourth.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:45:45.661722+00:00
-- url     : https://prove2.me/theorems/9d821128-3c5a-58aa-8860-f49355a9c8db
-- title:
--   Closing Lemma Fourth: main
-- statement:
--   The Closing Lemma Fourth construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsExtraSide.lean#L5-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsExtraSide.lean#L5-L23

import Mathlib
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraSide
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ClosingLemmaFourth

theorem GlobalTheory.ClosingLemmaFourth.main : ∀ {z : ℂ} {d : ℕ}, (0 : ℕ) < d → z ^ (2 : ℕ) = -(↑d : ℂ) →
    (starRingEnd ℂ : ℂ → ℂ) z = -z ∧ z ≠ (0 : ℂ) := by sorry
