-- Prove2me | Theorems.hex_b9.hex_e0.Thm_GlobalTheory_T_rowSplitFiniteArchimedeanParts_of_steps
-- name    : GlobalTheory.T.rowSplitFiniteArchimedeanParts_of_steps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:36:07.779383+00:00
-- url     : https://prove2.me/theorems/b9e0dfee-e226-5ab1-a4b6-2bd071aa6a4d
-- title:
--   T: row Split Finite Archimedean Parts of steps
-- statement:
--   The T construction uses the row Split Finite Archimedean Parts of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowSplitFiniteArchimedeanPartsOfStepsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowSplitFiniteArchimedeanPartsOfStepsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_72.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowSplitFiniteArchimedeanPartsOfSteps
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_StepAnalyticConstantsP
import Definitions.hex_5d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowSplitFiniteArchimedeanPartsOfStepsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic GlobalTheory.NGRow
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rowSplitFiniteArchimedeanParts_of_steps : StepAnalyticConstantsP → StepSizes → StepClass → StepNormals → StepPoints → StepHeight → NGCut2P := by sorry
