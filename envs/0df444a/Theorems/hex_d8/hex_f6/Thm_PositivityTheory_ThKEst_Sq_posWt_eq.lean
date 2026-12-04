-- Prove2me | Theorems.hex_d8.hex_f6.Thm_PositivityTheory_ThKEst_Sq_posWt_eq
-- name    : PositivityTheory.ThKEst.Sq.posWt_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:40:35.486479+00:00
-- url     : https://prove2.me/theorems/d8f67f20-fc00-5804-898d-534f6601bfa6
-- title:
--   Sq: pos Wt eq
-- statement:
--   The Sq construction uses the pos Wt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableIntegralHolds.lean#L94-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableIntegralHolds.lean#L94-L104

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_d5.hex_f6.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_ConeExp
import Definitions.hex_8e.hex_dc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableIntegralHolds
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

theorem PositivityTheory.ThKEst.Sq.posWt_eq (n d : ℕ) {q y : ℕ} (s : Fin q → ℝ) (t : Fin y → ℝ) :
    posWt n d s t = d * ∑ i, s i + n * ∑ j, t j - 2 * ∑ i, ∑ j, min (s i) (t j) := by sorry
