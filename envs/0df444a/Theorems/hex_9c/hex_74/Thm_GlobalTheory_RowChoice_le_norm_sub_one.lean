-- Prove2me | Theorems.hex_9c.hex_74.Thm_GlobalTheory_RowChoice_le_norm_sub_one
-- name    : GlobalTheory.RowChoice.le_norm_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:22.224374+00:00
-- url     : https://prove2.me/theorems/9c74c03f-46fc-44a3-8d9c-3a798698369c
-- title:
--   Row Choice: le norm sub one
-- statement:
--   The Row Choice construction uses the le norm sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodCharacterUniformlyAwayFromOne.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodCharacterUniformlyAwayFromOne.lean#L22-L36

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_47.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterUniformlyAwayFromOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RowChoice

theorem GlobalTheory.RowChoice.le_norm_sub_one {e : ℂ} {s c : ℝ} (he : ‖e‖ = Real.exp (-(2 * π * s)))
    (hs : c ≤ |s|) : 1 - Real.exp (-(2 * π * c)) ≤ ‖e - 1‖ := by sorry
