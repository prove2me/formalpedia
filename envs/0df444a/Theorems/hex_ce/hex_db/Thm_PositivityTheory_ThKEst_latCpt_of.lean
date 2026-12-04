-- Prove2me | Theorems.hex_ce.hex_db.Thm_PositivityTheory_ThKEst_latCpt_of
-- name    : PositivityTheory.ThKEst.latCpt_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:28:47.902681+00:00
-- url     : https://prove2.me/theorems/cedb519f-6831-5e25-a310-add0d92c9b85
-- title:
--   Th KEst: lat Cpt of
-- statement:
--   The Th KEst construction uses the lat Cpt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LatCpt.lean#L117-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LatCpt.lean#L117-L150

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_d9.hex_71.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open LatticeQuotientCompactness

theorem PositivityTheory.ThKEst.latCpt_of : LatCpt := by sorry
