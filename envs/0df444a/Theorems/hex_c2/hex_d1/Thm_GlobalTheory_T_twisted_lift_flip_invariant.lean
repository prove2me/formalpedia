-- Prove2me | Theorems.hex_c2.hex_d1.Thm_GlobalTheory_T_twisted_lift_flip_invariant
-- name    : GlobalTheory.T.twisted_lift_flip_invariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T06:02:44.538814+00:00
-- url     : https://prove2.me/theorems/c2d148d1-f08e-5ecb-a4fa-0f3e01b639b4
-- title:
--   T: twisted lift flip invariant
-- statement:
--   The T construction uses the twisted lift flip invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/TwistedLiftFlipInvariant.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/TwistedLiftFlipInvariant.lean#L37-L38

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_d8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlipOfWeilConvergenceAndTheta
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_90.hex_5e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_SquareCommutesWithAll
import Definitions.hex_dc.hex_69.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_CuspStepOfLargeFlipRun
import Definitions.hex_64.hex_d2.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_EndCuspLeadingFormListed
import Definitions.hex_1f.hex_9b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_FlipSequenceStartCondition
import Definitions.hex_3d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlipOfWeilConvergenceAndThetaStatement
import Definitions.hex_5b.hex_9f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TwistedLiftFlipInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RowClaim
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twisted_lift_flip_invariant : _root_.GlobalTheory.FunPr.ThetaLocalInputs → GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.LiftsCuspidal → GlobalTheory.SquareSt.WeilConvergence → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree → ConstK → StepFlip := by sorry
