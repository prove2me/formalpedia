-- Prove2me | Theorems.hex_5b.hex_39.Thm_Formalism_L2_Th1_G_TwoKernelNormBounds_constantCoeff_betaPair
-- name    : Formalism.L2.Th1.G.TwoKernelNormBounds.constantCoeff_betaPair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:11:44.104355+00:00
-- url     : https://prove2.me/theorems/5b39d959-13ae-4173-84d5-59bdc4ebb7ec
-- title:
--   Two Kernel Norm Bounds: constant Coeff beta Pair
-- statement:
--   The Two Kernel Norm Bounds construction uses the constant Coeff beta Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/RamifiedCurveKernels/PairedSquareJets/Kernel.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/RamifiedCurveKernels/PairedSquareJets/Kernel.lean#L20-L22

import Definitions.hex_b0.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementK
import Definitions.hex_93.hex_0a.Def_Formalism_GaussJetBounds_FinalB
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_f9.hex_23.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_HurwitzB
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_d3.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Kernel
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair jetPairPoly minorProd)
open Formalism.L2.Th1.G.TwoKernelNormBounds

theorem Formalism.L2.Th1.G.TwoKernelNormBounds.constantCoeff_betaPair {K : Type} [Field K] (H : Type) [Fintype H] (N0 N1 : ℕ) (u : H → K) :
    MvPowerSeries.constantCoeff (betaPair H N0 N1 u) = 0 := by sorry
