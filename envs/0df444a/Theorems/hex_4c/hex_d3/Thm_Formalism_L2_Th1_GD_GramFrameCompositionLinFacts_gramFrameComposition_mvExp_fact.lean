-- Prove2me | Theorems.hex_4c.hex_d3.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_gramFrameComposition_mvExp_fact
-- name    : Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.gramFrameComposition_mvExp_fact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:08:17.410479+00:00
-- url     : https://prove2.me/theorems/4cd3dbbe-057a-461b-adfb-e9eac91d6e86
-- title:
--   Gram Frame Composition Lin Facts: gram Frame Composition mv Exp fact
-- statement:
--   The Gram Frame Composition Lin Facts construction uses the gram Frame Composition mv Exp fact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/GramFrameCompositionMvExpFact.lean#L238-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/GramFrameCompositionMvExpFact.lean#L238-L258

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
variable [CharZero K]

theorem Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.gramFrameComposition_mvExp_fact {ι : Type} [Finite ι] {f : MvPowerSeries ι K}
    (hf : MvPowerSeries.constantCoeff f = 0) :
    tens4 (mvExp f) = mvExp (∑ k : Fin 4, inBlock k f) := by sorry
