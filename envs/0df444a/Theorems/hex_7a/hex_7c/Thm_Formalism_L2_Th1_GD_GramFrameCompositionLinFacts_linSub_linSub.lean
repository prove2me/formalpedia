-- Prove2me | Theorems.hex_7a.hex_7c.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_linSub_linSub
-- name    : Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.linSub_linSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:08:59.061074+00:00
-- url     : https://prove2.me/theorems/7a7cf4ef-b24f-4e1c-bfc1-c8be54294063
-- title:
--   Gram Frame Composition Lin Facts: lin Sub lin Sub
-- statement:
--   The Gram Frame Composition Lin Facts construction uses the lin Sub lin Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/GramFrameCompositionMvExpFact.lean#L33-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/GramFrameCompositionMvExpFact.lean#L33-L50

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G
open Formalism.L2.Th1.G.PairedSquareConstantCoefficients
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
variable {K : Type} [Field K]

theorem Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.linSub_linSub {n m p : Type} [Finite n] [Fintype m] [Fintype p] (A : n → m → K)
    (B : m → p → K) (f : MvPowerSeries n K) :
    linSub B (linSub A f) = linSub (fun i x => ∑ w, A i w * B w x) f := by sorry
