-- Prove2me | Theorems.hex_7b.hex_d7.Thm_GlobalTheory_rowNGP_of_siegelWeil_of_stepChoice
-- name    : GlobalTheory.rowNGP_of_siegelWeil_of_stepChoice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T12:18:09.366124+00:00
-- url     : https://prove2.me/theorems/7bd7cabc-235e-5915-a222-5bc6ad8d6203
-- title:
--   Global Theory: row NGP of siegel Weil of step Choice
-- statement:
--   The Global Theory construction uses the row NGP of siegel Weil of step Choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowPositivityOfSiegelWeilConstants.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowPositivityOfSiegelWeilConstants.lean#L11-L18

import Mathlib
import Definitions.hex_88.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsPos
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_99.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SwxsOfSiegelWeil
import Definitions.hex_52.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepPinExistsAndFormNGC
import Definitions.hex_44.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CorankOneNonGenericRowBoundClosedStatement
import Definitions.hex_b8.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowPositivityOfSiegelWeilConstants
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.rowNGP_of_siegelWeil_of_stepChoice :
    HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → Formalism.L2.SG.NGAnalytic.StepChoiceConstantsC →
      Formalism.L2.SG.NGAnalytic.StepThmBPinnedC → Formalism.L2.SG.RowsPos.RowNGP := by sorry
