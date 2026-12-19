-- Prove2me | Theorems.hex_93.hex_3a.Thm_GlobalTheory_T_normBig_of_lNe
-- name    : GlobalTheory.T.normBig_of_lNe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T07:22:28.132265+00:00
-- url     : https://prove2.me/theorems/933a1a32-c47f-530f-acbc-f53ee1748e44
-- title:
--   T: norm Big of l Ne
-- statement:
--   The T construction uses the norm Big of l Ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/NormBigOfNonvanishing.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/NormBigOfNonvanishing.lean#L48-L49

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_74.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormBigOfNonvanishing
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_b4.hex_9b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaLiftPeterssonNormEqRallisIntegral
import Definitions.hex_16.hex_c7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BigThetaLiftNeZeroOfPeterssonNorm
import Definitions.hex_a3.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormBigOfNonvanishingStatement
import Definitions.hex_58.hex_9c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_NormBigOfNonvanishing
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

theorem GlobalTheory.T.normBig_of_lNe : _root_.GlobalTheory.FunPr.ThetaLocalInputs → (∀ D, GlobalTheory.NormSum.Inp D) → LNe → NormBig := by sorry
