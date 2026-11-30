-- Prove2me | Theorems.hex_d9.hex_5a.Thm_P2M_GlobalTheory_EvenTheta_Isog_norm_sub_le_max__ad6f1c1366d6
-- name    : P2M_GlobalTheory_EvenTheta_Isog_norm_sub_le_max__ad6f1c1366d6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:06:13.266567+00:00
-- url     : https://prove2.me/theorems/d95aefd5-a99c-5331-883e-257b3ea4b9ad
-- title:
--   P2 M Global Theory Even Theta Isog norm sub le max  ad6f1c1366d6: P2 M Global Theory Even Theta Isog norm sub le max  ad6f1c1366d6
-- statement:
--   The P2 M Global Theory Even Theta Isog norm sub le max  ad6f1c1366d6 construction uses the P2 M Global Theory Even Theta Isog norm sub le max  ad6f1c1366d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffNormLeOneOfIsogenySeriesIdentities.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffNormLeOneOfIsogenySeriesIdentities.lean#L25-L27

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_53.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralSeriesOfCommonDivisorLineProductsStatement
import Definitions.hex_65.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesCoeffNormLeOneFunctionalEquationPadicStatement
import Definitions.hex_d8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesSupNormMulPadicComplexStatement
import Definitions.hex_88.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicComplexIntegralBoundedSeriesLawsStatement
import Definitions.hex_8e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffNormLeOneOfIsogenySeriesIdentities
import Theorems.hex_c5.hex_8f.Thm_P2M_GlobalTheory_EvenTheta_SerRing_norm_sub_le_max__2897202cacff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.EvenTheta GlobalTheory.EvenTheta.Isog
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_EvenTheta_Isog_norm_sub_le_max__ad6f1c1366d6 (a b : ℂ_[p]) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by sorry

alias «GlobalTheory».«EvenTheta».«Isog».«norm_sub_le_max'» := P2M_GlobalTheory_EvenTheta_Isog_norm_sub_le_max__ad6f1c1366d6
