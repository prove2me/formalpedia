-- Prove2me | Theorems.hex_c7.hex_9b.Thm_PositivityTheory_ThKEst_Sq_sum_cut
-- name    : PositivityTheory.ThKEst.Sq.sum_cut
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:40:29.912062+00:00
-- url     : https://prove2.me/theorems/c79b0889-47fe-5482-b3c9-940721853b0f
-- title:
--   Sq: sum cut
-- statement:
--   The Sq construction uses the sum cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableIntegralHolds.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableIntegralHolds.lean#L36-L42

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_d5.hex_f6.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_ConeExp
import Definitions.hex_8e.hex_dc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableIntegralHolds
import Theorems.hex_36.hex_a1.Thm_Formalism_LFunctionChainParameters_characterSumData_sum_cut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sq
open scoped ENNReal
open MeasureTheory Finset PositivityTheory.ThKEst

theorem PositivityTheory.ThKEst.Sq.sum_cut {q N : ℕ} (hN : q ≤ N) (g : ℕ → ℝ) :
    ∑ j : Fin q, g j = ∑ j ∈ range N, if j < q then g j else 0 := by sorry
