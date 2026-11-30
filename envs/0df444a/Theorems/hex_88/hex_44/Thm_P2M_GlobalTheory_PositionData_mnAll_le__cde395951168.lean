-- Prove2me | Theorems.hex_88.hex_44.Thm_P2M_GlobalTheory_PositionData_mnAll_le__cde395951168
-- name    : P2M_GlobalTheory_PositionData_mnAll_le__cde395951168
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:25:23.522727+00:00
-- url     : https://prove2.me/theorems/8844f9e5-6468-46f3-934c-e9714c315a66
-- title:
--   P2 M Global Theory Position Data mn All le  cde395951168: P2 M Global Theory Position Data mn All le  cde395951168
-- statement:
--   The P2 M Global Theory Position Data mn All le  cde395951168 construction uses the P2 M Global Theory Position Data mn All le  cde395951168 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpPositionConditionsAtLetter.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpPositionConditionsAtLetter.lean#L32-L33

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

theorem P2M_GlobalTheory_PositionData_mnAll_le__cde395951168 (Fl Fc : Finset ℤ) {z : ℤ} (hz : z ∈ Fl ∪ Fc) : mnAll Fl Fc ≤ z := by sorry

alias «GlobalTheory».«PositionData».«mnAll_le'» := P2M_GlobalTheory_PositionData_mnAll_le__cde395951168
