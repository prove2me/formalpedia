-- Prove2me | Theorems.hex_b3.hex_0b.Thm_PositivityTheory_ThKEst_Sq_cone_exponent_bound_holds
-- name    : PositivityTheory.ThKEst.Sq.cone_exponent_bound_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:12:43.584852+00:00
-- url     : https://prove2.me/theorems/b30b1515-a314-54a1-91f3-662777a8eb28
-- title:
--   Sq: cone exponent bound holds
-- statement:
--   The Sq construction uses the cone exponent bound holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableIntegralHolds.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableIntegralHolds.lean#L11-L26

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

theorem PositivityTheory.ThKEst.Sq.cone_exponent_bound_holds : ConeExp := by sorry
