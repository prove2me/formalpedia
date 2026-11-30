-- Prove2me | Theorems.hex_4d.hex_04.Thm_PI_BICNZ_integrable_of_be_eq
-- name    : PI.BICNZ.integrable_of_be_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:42:00.40922+00:00
-- url     : https://prove2.me/theorems/4d04b2c6-0cf0-5b3f-96de-543ebbd7a4eb
-- title:
--   BICNZ: integrable of be eq
-- statement:
--   The BICNZ construction uses the integrable of be eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanCoefficientNonzero/Development.lean#L95-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanCoefficientNonzero/Development.lean#L95-L112

import Definitions.hex_0f.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BetaCut
import Definitions.hex_c6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationScalesHeisenbergMeasure
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_dd.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralZeroFrequencyInvariant
import Definitions.hex_97.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Development
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.BICNZ
open Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.BetaCut

theorem PI.BICNZ.integrable_of_be_eq {k r : ℕ} {Wp H : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [CompleteSpace Wp] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (z : Fin (2 * r + k + 1) → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (σ : Mat k r → (H →L[ℂ] H))
    (μW μN : Measure (Mt k r)) (v : H) (w ξ : Wp)
    (hbe : Formalism.FourierDecayAlt.ThreeDimData.be z cStd π σ μW μN v v = (innerSL ℂ w).smulRight w) (hw : ⟪w, ξ⟫_ℂ ≠ 0) :
    Integrable (Formalism.FourierDecayAlt.ThreeDimData.beInt z cStd π σ v v) (μW.prod μN) := by sorry
