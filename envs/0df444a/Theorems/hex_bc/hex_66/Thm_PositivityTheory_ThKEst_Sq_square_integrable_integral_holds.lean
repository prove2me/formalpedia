-- Prove2me | Theorems.hex_bc.hex_66.Thm_PositivityTheory_ThKEst_Sq_square_integrable_integral_holds
-- name    : PositivityTheory.ThKEst.Sq.square_integrable_integral_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:40:46.44936+00:00
-- url     : https://prove2.me/theorems/bc669233-c32d-59fa-afd2-f6fc6cac882e
-- title:
--   Sq: square integrable integral holds
-- statement:
--   The Sq construction uses the square integrable integral holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableIntegralHolds.lean#L72-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableIntegralHolds.lean#L72-L92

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

theorem PositivityTheory.ThKEst.Sq.square_integrable_integral_holds : ConeIntegralsFinite := by sorry
