-- Prove2me | Theorems.hex_b4.hex_74.Thm_Formalism_L2_Th1_G_GramFrameCompositionTwoFacts_rescale_of_odd_coeff
-- name    : Formalism.L2.Th1.G.GramFrameCompositionTwoFacts.rescale_of_odd_coeff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T07:32:23.133789+00:00
-- url     : https://prove2.me/theorems/b4746ae2-7006-5baa-beab-228de869a760
-- title:
--   Gram Frame Composition Two Facts: rescale of odd coeff
-- statement:
--   The Gram Frame Composition Two Facts construction uses the rescale of odd coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/RamifiedCurveKernels/PairedSquareJets/ThetaZeroJetsCurveHolds.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/RamifiedCurveKernels/PairedSquareJets/ThetaZeroJetsCurveHolds.lean#L37-L43

import Definitions.hex_26.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementT
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_f9.hex_23.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_HurwitzB
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_13.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_BridgeTwoMore
import Definitions.hex_93.hex_0a.Def_Formalism_GaussJetBounds_FinalB
import Definitions.hex_cc.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_ThetaZeroJetsCurveHolds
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
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg xPlus)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair)
open Formalism.L2.Th1.G.GramFrameCompositionTwoFacts
variable {K : Type} [Field K] [CharZero K]

theorem Formalism.L2.Th1.G.GramFrameCompositionTwoFacts.rescale_of_odd_coeff {f : PowerSeries K} (h : ∀ n : ℕ, Odd n → PowerSeries.coeff n f = 0) :
    PowerSeries.rescale (-1 : K) f = f := by sorry
