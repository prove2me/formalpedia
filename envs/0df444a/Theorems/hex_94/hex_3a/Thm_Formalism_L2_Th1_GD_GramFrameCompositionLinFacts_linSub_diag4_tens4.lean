-- Prove2me | Theorems.hex_94.hex_3a.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_linSub_diag4_tens4
-- name    : Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.linSub_diag4_tens4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:25:18.088048+00:00
-- url     : https://prove2.me/theorems/943a4ce3-444e-4951-a691-f877c543cbca
-- title:
--   Gram Frame Composition Lin Facts: lin Sub diag4 tens4
-- statement:
--   The Gram Frame Composition Lin Facts construction uses the lin Sub diag4 tens4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/GramFrameCompositionMvExpFact.lean#L172-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/GramFrameCompositionMvExpFact.lean#L172-L176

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

theorem Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.linSub_diag4_tens4 {n ν : Type} [Finite n] [Fintype ν] (M : n → ν → K)
    (T : MvPowerSeries n K) : linSub (diag4 M) (tens4 T) = tens4 (linSub M T) := by sorry
