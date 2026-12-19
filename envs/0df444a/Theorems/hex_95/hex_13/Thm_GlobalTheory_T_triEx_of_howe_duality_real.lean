-- Prove2me | Theorems.hex_95.hex_13.Thm_GlobalTheory_T_triEx_of_howe_duality_real
-- name    : GlobalTheory.T.triEx_of_howe_duality_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T07:20:20.293481+00:00
-- url     : https://prove2.me/theorems/95134500-c111-5b77-9b70-69b7912b0cc1
-- title:
--   T: tri Ex of howe duality real
-- statement:
--   The T construction uses the tri Ex of howe duality real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/TripleExistenceOfTheta.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/TripleExistenceOfTheta.lean#L49-L50

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_e4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleExistenceOfTheta
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_07.hex_24.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BottomThetaNormEqProdLocalFactors
import Definitions.hex_1c.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_FirstOccurrenceThetaLiftNeZero
import Definitions.hex_73.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleExistenceOfThetaStatement
import Definitions.hex_f3.hex_08.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TripleExistenceOfTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SqTop
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.triEx_of_howe_duality_real : GlobalTheory.Published.HoweDualityReal → _root_.GlobalTheory.FunPr.ThetaLocalInputs → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching → LNe → TriEx := by sorry
