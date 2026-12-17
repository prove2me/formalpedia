-- Prove2me | Theorems.hex_62.hex_19.Thm_GlobalTheory_FrameDegSize_third_le_log_rootDiscr
-- name    : GlobalTheory.FrameDegSize.third_le_log_rootDiscr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:43:20.687586+00:00
-- url     : https://prove2.me/theorems/62195296-b8ca-5f86-8740-d0121be07cdf
-- title:
--   Frame Deg Size: third le log root Discr
-- statement:
--   The Frame Deg Size construction uses the third le log root Discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfSubMulLogOmLe.lean#L12-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfSubMulLogOmLe.lean#L12-L39

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfSubMulLogOmLe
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

theorem GlobalTheory.FrameDegSize.third_le_log_rootDiscr {E : Type} [Field E] [NumberField E] (h : 1 < Module.finrank ℚ E) :
    (1 : ℝ) / 3 ≤ Real.log (rootDiscr E) := by sorry
