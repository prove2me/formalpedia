-- Prove2me | Theorems.hex_98.hex_74.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_inQ_rescale
-- name    : Formalism.L2.KerInert.Sigma.ChartWirtingerDerivatives.inQ_rescale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:02:42.24836+00:00
-- url     : https://prove2.me/theorems/9874dc0b-8fe4-5546-bdf6-a8940f8b74de
-- title:
--   Chart Wirtinger Derivatives: in Q rescale
-- statement:
--   The Chart Wirtinger Derivatives construction uses the in Q rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SigmaAlg.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SigmaAlg.lean#L114-L115

import Mathlib
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsSigma
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
import Definitions.hex_a2.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_ExistsPeriodPairOfIsLat
import Definitions.hex_7b.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LamConjTheta0
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Sigma
open Formalism.L2.KerInert.Sigma.ChartWirtingerDerivatives
open PowerSeries

theorem Formalism.L2.KerInert.Sigma.ChartWirtingerDerivatives.inQ_rescale {f : PowerSeries ℂ} (hf : InQ f) {a : ℂ} (ha : a ∈ Formalism.MainNotions.TaylorLogMetric.Qbar) : InQ (rescale a f) := by sorry
