-- Prove2me | Theorems.hex_94.hex_9a.Thm_PositivityTheory_ThKG_Tow_weilEx_of
-- name    : PositivityTheory.ThKG.Tow.weilEx_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:28:26.657131+00:00
-- url     : https://prove2.me/theorems/949ae4e3-c7a6-550c-8f0f-625c0a122f25
-- title:
--   Tow: weil Ex of
-- statement:
--   The Tow construction uses the weil Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/WeilExOf.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/WeilExOf.lean#L13-L28

import Definitions.hex_64.hex_9d.Def_Development_WeilBound_ThetaLifts_TowerModels_DetHerm
import Definitions.hex_a3.hex_82.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_dd.hex_c6.Def_Development_WeilBound_ThetaLifts_TowerModels_Hypotheses2
import Definitions.hex_af.hex_a1.Def_Development_WeilBound_ThetaLifts_TowerModels_WeilExOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK

theorem PositivityTheory.ThKG.Tow.weilEx_of (h : WeilPairExists) : WeilEx := by sorry
