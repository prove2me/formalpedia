-- Prove2me | Theorems.hex_50.hex_c0.Thm_GlobalTheory_T_sum_size_bound_opposite_conjugation
-- name    : GlobalTheory.T.sum_size_bound_opposite_conjugation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:15:47.498772+00:00
-- url     : https://prove2.me/theorems/50c0efbb-ce58-5350-bc4b-23b8342db324
-- title:
--   T: sum size bound opposite conjugation
-- statement:
--   The T construction uses the sum size bound opposite conjugation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ArchimedeanSumSizeOppositeConjugate.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ArchimedeanSumSizeOppositeConjugate.lean#L18-L19

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_7f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteRowOfDictionaryDepth
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_94.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_KernelConjMeanPairingStandardKType
import Definitions.hex_08.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteRowOfDictionaryDepthStatement
import Definitions.hex_c5.hex_e7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ArchimedeanSumSizeOppositeConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_size_bound_opposite_conjugation : _root_.GlobalTheory.FunPr.ThetaLocalInputs → (∀ D, GlobalTheory.NormSum.Inp D) → DictK → DepthK → InfRowK := by sorry
