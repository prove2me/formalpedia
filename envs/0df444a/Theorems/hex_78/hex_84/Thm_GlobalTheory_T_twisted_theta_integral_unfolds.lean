-- Prove2me | Theorems.hex_78.hex_84.Thm_GlobalTheory_T_twisted_theta_integral_unfolds
-- name    : GlobalTheory.T.twisted_theta_integral_unfolds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T06:03:08.517078+00:00
-- url     : https://prove2.me/theorems/78847c78-b330-5f42-9924-8dfe85b758e7
-- title:
--   T: twisted theta integral unfolds
-- statement:
--   The T construction uses the twisted theta integral unfolds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/TwistedThetaIntegralUnfolding.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/TwistedThetaIntegralUnfolding.lean#L37-L38

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_f1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingOfCuspidalLifts
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_aa.hex_40.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TwistedIterateEventuallyLarge
import Definitions.hex_3c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingOfCuspidalLiftsStatement
import Definitions.hex_6e.hex_da.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TwistedThetaIntegralUnfolding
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

theorem GlobalTheory.T.twisted_theta_integral_unfolds : _root_.GlobalTheory.FunPr.ThetaLocalInputs → GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.LiftsCuspidal → SumOKK → StepUnfold := by sorry
