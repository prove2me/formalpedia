-- Prove2me | Theorems.hex_57.hex_56.Thm_Formalism_L2_Th1_GD_JL_norm_sum_le_one
-- name    : Formalism.L2.Th1.GD.JL.norm_sum_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:32:27.417033+00:00
-- url     : https://prove2.me/theorems/5756d1f0-0e17-4d42-8f03-792871d71fbe
-- title:
--   JL: norm sum le one
-- statement:
--   The JL construction uses the norm sum le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/JetsLin.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/JetsLin.lean#L16-L18

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_e7.hex_5e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveJetsUnramifiedHolds
import Definitions.hex_ce.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_JetsLin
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.GD.JL

theorem Formalism.L2.Th1.GD.JL.norm_sum_le_one {K : Type} [NormedField K] [IsUltrametricDist K] {α : Type} (s : Finset α)
    (f : α → K) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 := by sorry
