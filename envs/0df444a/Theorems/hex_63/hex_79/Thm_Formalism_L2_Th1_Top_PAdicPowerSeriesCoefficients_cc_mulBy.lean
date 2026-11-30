-- Prove2me | Theorems.hex_63.hex_79.Thm_Formalism_L2_Th1_Top_PAdicPowerSeriesCoefficients_cc_mulBy
-- name    : Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients.cc_mulBy
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:45:46.477564+00:00
-- url     : https://prove2.me/theorems/637956fb-984b-5a47-9cf9-4c963873e659
-- title:
--   PAdic Power Series Coefficients: cc mul By
-- statement:
--   The PAdic Power Series Coefficients construction uses the cc mul By property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/OfClosedInt.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/OfClosedInt.lean#L45-L47

import Definitions.hex_0c.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthShapeOne
import Definitions.hex_d3.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Joints
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_0b.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OfClosedInt
import Theorems.hex_ad.hex_72.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_cc_mulBy
import Theorems.hex_d6.hex_e4.Thm_Formalism_L2_Th1_C_USideA_cc_mulBy
import Theorems.hex_e2.hex_a9.Thm_Formalism_L2_Th1_C_USideB_cc_mulBy
import Theorems.hex_ff.hex_a7.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_cc_mulBy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.G (unitBall)
open Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients
variable {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (φ : K →+* K')

theorem Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients.cc_mulBy {l : ℕ} (hl : 2 ≤ l) (a : K) :
    PowerSeries.constantCoeff (Formalism.L2.Th1.C.mulBy (lgF K l) (expF K l) a) = 0 := by sorry
