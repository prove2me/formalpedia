-- Prove2me | Theorems.hex_54.hex_8a.Thm_GlobalTheory_NGRow_stepAnalyticP_of_steps
-- name    : GlobalTheory.NGRow.stepAnalyticP_of_steps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:20:44.944541+00:00
-- url     : https://prove2.me/theorems/548a042c-bbc4-53bf-8e73-6ed8478295f5
-- title:
--   NGRow: step Analytic P of steps
-- statement:
--   The NGRow construction uses the step Analytic P of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowAnalyticFactsOfFourSteps.lean#L17-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowAnalyticFactsOfFourSteps.lean#L17-L44

import Mathlib
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_StepAnalyticConstantsP
import Definitions.hex_95.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowAnalyticFactsOfFourSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
  GlobalTheory.NGRow
open GlobalTheory GlobalTheory.NGRow
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.NGRow.stepAnalyticP_of_steps : StepPinExists → StepVanishPinned → StepLocGenPinnedC → StepThmBPinnedP →
    StepAnalyticP := by sorry
