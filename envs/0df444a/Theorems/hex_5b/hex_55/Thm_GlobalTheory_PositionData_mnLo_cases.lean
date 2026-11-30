-- Prove2me | Theorems.hex_5b.hex_55.Thm_GlobalTheory_PositionData_mnLo_cases
-- name    : GlobalTheory.PositionData.mnLo_cases
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:52:43.260963+00:00
-- url     : https://prove2.me/theorems/5b55c1be-24f4-4bd7-9eda-1bcb80aae3f2
-- title:
--   Position Data: mn Lo cases
-- statement:
--   The Position Data construction uses the mn Lo cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpPositionConditionsAtLetter.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpPositionConditionsAtLetter.lean#L26-L27

import Mathlib
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_39.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemIntPts
import Definitions.hex_7f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpPositionConditionsAtLetter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open GlobalTheory GlobalTheory.PositionData

theorem GlobalTheory.PositionData.mnLo_cases (Fl : Finset ℤ) : mnLo Fl = 0 ∨ mnLo Fl ∈ Fl := by sorry
