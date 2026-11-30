-- Prove2me | Theorems.hex_8a.hex_3d.Thm_GlobalTheory_PositionData_le_mxAll_of_mem
-- name    : GlobalTheory.PositionData.le_mxAll_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:08:59.646919+00:00
-- url     : https://prove2.me/theorems/8a3dcee5-ce48-51b5-a36f-f37b8893fdda
-- title:
--   Position Data: le mx All of mem
-- statement:
--   The Position Data construction uses the le mx All of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpPositionConditionsAtLetter.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpPositionConditionsAtLetter.lean#L38-L40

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

theorem GlobalTheory.PositionData.le_mxAll_of_mem (t : ℕ) (Fl Fc : Finset ℤ) {z : ℤ} (hz : z ∈ Fl ∪ Fc) :
    z ≤ mxAll t Fl Fc := by sorry
