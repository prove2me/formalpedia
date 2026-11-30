-- Prove2me | Theorems.hex_d1.hex_86.Thm_GlobalTheory_TauPeriod_exists_entry_mulVec_ge
-- name    : GlobalTheory.TauPeriod.exists_entry_mulVec_ge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:32:54.090688+00:00
-- url     : https://prove2.me/theorems/d1868e09-ba99-562f-936b-bfcbd89b23ab
-- title:
--   Tau Period: exists entry mul Vec ge
-- statement:
--   The Tau Period construction uses the exists entry mul Vec ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodCharacterBoundedAwayOne.lean#L40-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodCharacterBoundedAwayOne.lean#L40-L73

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_46.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterBoundedAwayOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TauPeriod

theorem GlobalTheory.TauPeriod.exists_entry_mulVec_ge {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (hA : IsUnit A.det) :
    ∃ c > 0, ∀ v : Fin g → ℝ, v ≠ 0 → ∃ k, c * ‖v‖ ≤ |(A *ᵥ v) k| := by sorry
