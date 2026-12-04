-- Prove2me | Theorems.hex_d5.hex_8f.Thm_PositivityTheory_ThKEst_Sq_ext_nonneg
-- name    : PositivityTheory.ThKEst.Sq.ext_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:40:12.208769+00:00
-- url     : https://prove2.me/theorems/d58fff69-e7b0-5058-bdb3-d3d9234c0912
-- title:
--   Sq: ext nonneg
-- statement:
--   The Sq construction uses the ext nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableIntegralHolds.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableIntegralHolds.lean#L44-L48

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

theorem PositivityTheory.ThKEst.Sq.ext_nonneg {y : ℕ} {t : Fin y → ℝ} (ht : t ∈ Cone y) (j : ℕ) : 0 ≤ ext t j := by sorry
