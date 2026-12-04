-- Prove2me | Theorems.hex_ab.hex_da.Thm_PositivityTheory_ThKG_Tow_modelEx
-- name    : PositivityTheory.ThKG.Tow.modelEx
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:36:38.892524+00:00
-- url     : https://prove2.me/theorems/abdafcf9-d53b-53f5-912a-2fb7b33ca5bf
-- title:
--   Tow: model Ex
-- statement:
--   The Tow construction uses the model Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/ModelEx.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/ModelEx.lean#L15-L34

import Definitions.hex_64.hex_9d.Def_Development_WeilBound_ThetaLifts_TowerModels_DetHerm
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_e7.hex_b2.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ExistsRationalDarbouxCoordinatesTensorHermitian
import Definitions.hex_bd.hex_91.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_cd.hex_ef.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ExistsFinitePlaceVacuumAnyDarbouxCoordinates
import Definitions.hex_c8.hex_15.Def_Development_WeilBound_ThetaLifts_TowerModels_ModelEx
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

theorem PositivityTheory.ThKG.Tow.modelEx : ModelEx := by sorry
