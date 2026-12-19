-- Prove2me | Theorems.hex_52.hex_dc.Thm_GlobalTheory_T_weil_lie_algebra_scalar_action
-- name    : GlobalTheory.T.weil_lie_algebra_scalar_action
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T01:06:06.926922+00:00
-- url     : https://prove2.me/theorems/52dcecc2-eb86-56fb-8c46-883e69d18fcf
-- title:
--   T: weil lie algebra scalar action
-- statement:
--   The T construction uses the weil lie algebra scalar action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/WeilLieAlgebraScalarAction.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/WeilLieAlgebraScalarAction.lean#L55-L56

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_18.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieScalar
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_dd.hex_30.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ExistsGenericRepresentation
import Definitions.hex_8b.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_MetaplecticSplittingUniqueUpToCharacter
import Definitions.hex_41.hex_54.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_RealLiftCharacterTraceHasDerivAt
import Definitions.hex_a7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieScalarStatement
import Definitions.hex_cc.hex_62.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_WeilLieAlgebraScalarAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weil_lie_algebra_scalar_action : _root_.GlobalTheory.FunPr.ThetaLocalInputs → GlobalTheory.RealLift.DerEx → GlobalTheory.RealLift.VacLine → GlobalTheory.RealLift.LieScalar := by sorry
