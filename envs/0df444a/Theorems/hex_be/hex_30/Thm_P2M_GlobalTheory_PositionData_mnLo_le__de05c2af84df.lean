-- Prove2me | Theorems.hex_be.hex_30.Thm_P2M_GlobalTheory_PositionData_mnLo_le__de05c2af84df
-- name    : P2M_GlobalTheory_PositionData_mnLo_le__de05c2af84df
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:56:41.510156+00:00
-- url     : https://prove2.me/theorems/be30a213-3320-42b7-8d03-de9e90f06467
-- title:
--   P2 M Global Theory Position Data mn Lo le  de05c2af84df: P2 M Global Theory Position Data mn Lo le  de05c2af84df
-- statement:
--   The P2 M Global Theory Position Data mn Lo le  de05c2af84df construction uses the P2 M Global Theory Position Data mn Lo le  de05c2af84df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpPositionConditionsAtLetter.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpPositionConditionsAtLetter.lean#L14-L15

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

theorem P2M_GlobalTheory_PositionData_mnLo_le__de05c2af84df (Fl : Finset ℤ) {z : ℤ} (hz : z ∈ Fl) : mnLo Fl ≤ z := by sorry

alias «GlobalTheory».«PositionData».«mnLo_le'» := P2M_GlobalTheory_PositionData_mnLo_le__de05c2af84df
