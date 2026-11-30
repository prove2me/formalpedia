-- Prove2me | Theorems.hex_77.hex_2b.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_jetsIn_quadForm
-- name    : Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.jetsIn_quadForm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:17:36.354109+00:00
-- url     : https://prove2.me/theorems/772b931a-c6cd-4373-948c-95087f899f8b
-- title:
--   Gram Frame Composition Lin Facts: jets In quad Form
-- statement:
--   The Gram Frame Composition Lin Facts construction uses the jets In quad Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/GramFrameCompositionMvExpFact.lean#L222-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/GramFrameCompositionMvExpFact.lean#L222-L234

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

theorem Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.jetsIn_quadForm {R : Subring K} {m : Type} [Fintype m] {q : m → m → K}
    (hq : ∀ x y, q x y ∈ R) : JetsIn R (quadForm q) := by sorry
