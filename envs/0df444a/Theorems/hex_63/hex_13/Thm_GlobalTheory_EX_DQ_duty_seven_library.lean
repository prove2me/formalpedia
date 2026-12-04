-- Prove2me | Theorems.hex_63.hex_13.Thm_GlobalTheory_EX_DQ_duty_seven_library
-- name    : GlobalTheory.EX.DQ.duty_seven_library
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:11:20.624704+00:00
-- url     : https://prove2.me/theorems/63135880-c42b-50c0-af2b-2c002af07241
-- title:
--   DQ: duty seven library
-- statement:
--   The DQ construction uses the duty seven library property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DutySevenLibrary.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DutySevenLibrary.lean#L15-L23

import Mathlib
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
import Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
import Definitions.hex_97.hex_f7.Def_Formalism_SharpRestriction_PageFix
import Definitions.hex_4b.hex_3c.Def_Formalism_SharpRestriction_Divisibility_SmallFirstModulusBelowScale
import Definitions.hex_a3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesEight
import Definitions.hex_d5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PageDutiesOfClassSeven
import Definitions.hex_4f.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightAdmissibleSmallSharesAtPoint
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DutySevenLibrary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.DQ
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk GlobalTheory.EX GlobalTheory.Fc

theorem GlobalTheory.EX.DQ.duty_seven_library : ∀ (eps : ℝ) (Fm : FamP eps), DQ.Duty7 Fm → Formalism.MainNotions.PageFix Fm ∧ Formalism.MainNotions.PageWin Fm ∧
    Formalism.MainNotions.DIV.Align.SmallFirstModulusBelowScale Fm ∧ Formalism.MainNotions.TameDistinctF Fm ∧ Formalism.MainNotions.ChosenWall Fm ∧ DQ.TupUsedF Fm ∧ DQ.TwAllF Fm := by sorry
