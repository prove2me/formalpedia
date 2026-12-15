-- Prove2me | Theorems.hex_85.hex_15.Thm_GlobalTheory_T_covolX_of_truncation_badSet_lambda_lowBound
-- name    : GlobalTheory.T.covolX_of_truncation_badSet_lambda_lowBound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T16:04:04.702774+00:00
-- url     : https://prove2.me/theorems/851596f7-35b7-5e22-9186-9a63b1e89c4e
-- title:
--   T: covol X of truncation bad Set lambda low Bound
-- statement:
--   The T construction uses the covol X of truncation bad Set lambda low Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/CovolXOfStepsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/CovolXOfStepsStatement.lean#L11-L12

import Definitions.hex_6a.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeFromGramAndBoundsStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_76.hex_a8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LiftLambdaBound
import Definitions.hex_91.hex_b0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CovolXOfSteps
import Definitions.hex_2d.hex_2f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CovolXOfStepsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory.CovTop GlobalTheory.BigTop
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.covolX_of_truncation_badSet_lambda_lowBound : _root_.GlobalTheory.CovTop.GramCondition → _root_.GlobalTheory.CovTop.LiftRecursive → _root_.GlobalTheory.CovTop.LiftTruncation → _root_.GlobalTheory.CovTop.LiftBadSet → _root_.GlobalTheory.CovTop.LiftLambdaBound → _root_.GlobalTheory.CovTop.SizeCondition → _root_.GlobalTheory.CovTop.CoreBound' → _root_.GlobalTheory.CovTop.LiftLowBound → _root_.GlobalTheory.CovTop.CovolumeBoundOfX := by sorry
