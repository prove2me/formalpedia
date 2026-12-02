-- Prove2me | Theorems.hex_82.hex_7b.Thm_P2M_GlobalTheory_PositionData_le_mxLo__7a8daa777c05
-- name    : P2M_GlobalTheory_PositionData_le_mxLo__7a8daa777c05
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:53:23.489706+00:00
-- url     : https://prove2.me/theorems/827be3d4-4f0d-4356-99de-9cb6e9756b14
-- title:
--   P2 M Global Theory Position Data le mx Lo  7a8daa777c05: P2 M Global Theory Position Data le mx Lo  7a8daa777c05
-- statement:
--   The P2 M Global Theory Position Data le mx Lo  7a8daa777c05 construction uses the P2 M Global Theory Position Data le mx Lo  7a8daa777c05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpPositionConditionsAtLetter.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpPositionConditionsAtLetter.lean#L17-L18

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

theorem P2M_GlobalTheory_PositionData_le_mxLo__7a8daa777c05 (t : ℕ) (Fl : Finset ℤ) : (t : ℤ) - 1 ≤ mxLo t Fl := by sorry

alias «GlobalTheory».«PositionData».«le_mxLo'» := P2M_GlobalTheory_PositionData_le_mxLo__7a8daa777c05
