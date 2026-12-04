-- Prove2me | Theorems.hex_ad.hex_0e.Thm_Formalism_L2_AlgTh_LocalJetRescaling_jets_rescale
-- name    : Formalism.L2.AlgTh.LocalJetRescaling.jets_rescale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:57:37.2376+00:00
-- url     : https://prove2.me/theorems/ad0e5ce7-fd6f-5bf2-8075-085d0e410cc3
-- title:
--   Local Jet Rescaling: jets rescale
-- statement:
--   The Local Jet Rescaling construction uses the jets rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/TensorFourthPowerScaling.lean#L44-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/TensorFourthPowerScaling.lean#L44-L66

import Definitions.hex_6b.hex_61.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementC
import Definitions.hex_d3.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_HasSubstBlock
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Definitions.hex_4f.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Inertia
import Definitions.hex_68.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_AgreeOnAdjoin
import Definitions.hex_8a.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenCompatOf
import Definitions.hex_16.hex_12.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenFrameEOf
import Definitions.hex_01.hex_8b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Tensor
import Definitions.hex_36.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenFinal
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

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
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4 opU taylorMv)
open Formalism.L2.Th1.Top (IsLatH thetaZ)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.GD (LocNorm InMul thetaLin frameM hOK)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair)
open Formalism.L2.AlgTh.LocalJetRescaling

theorem Formalism.L2.AlgTh.LocalJetRescaling.jets_rescale (hS : LinScale) (p : ℕ) [Fact p.Prime] (m : Type) [Fintype m] [DecidableEq m]
    (N' M : ℕ) (hN' : ¬ p ∣ N') (f : MvPowerSeries m ℂ_[p])
    (hf : JetsIntegral (linSub (scl m ((N' * M : ℕ) : ℂ_[p])) f)) :
    JetsIntegral (linSub (scl m (M : ℂ_[p])) f) := by sorry
