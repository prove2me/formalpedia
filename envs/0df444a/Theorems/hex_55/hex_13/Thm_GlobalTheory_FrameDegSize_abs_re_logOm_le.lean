-- Prove2me | Theorems.hex_55.hex_13.Thm_GlobalTheory_FrameDegSize_abs_re_logOm_le
-- name    : GlobalTheory.FrameDegSize.abs_re_logOm_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:55:34.47256+00:00
-- url     : https://prove2.me/theorems/55137dfd-a5c3-5815-9b5b-c6cef5dc217d
-- title:
--   Frame Deg Size: abs re log Om le
-- statement:
--   The Frame Deg Size construction uses the abs re log Om le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfSubMulLogOmLe.lean#L50-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfSubMulLogOmLe.lean#L50-L71

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfSubMulLogOmLe
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.FrameDegSize

theorem GlobalTheory.FrameDegSize.abs_re_logOm_le {E : Type} [Field E] [NumberField E] (h : 1 < Module.finrank ℚ E) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) :
    |(GlobalTheory.CM.logOm E χ).re| ≤ 13 * Real.log (rootDiscr E) + |(deriv χ.LFunction 1 / χ.LFunction 1).re| := by sorry
