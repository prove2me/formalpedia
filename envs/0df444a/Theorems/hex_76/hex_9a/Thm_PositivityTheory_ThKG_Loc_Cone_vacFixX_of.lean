-- Prove2me | Theorems.hex_76.hex_9a.Thm_PositivityTheory_ThKG_Loc_Cone_vacFixX_of
-- name    : PositivityTheory.ThKG.Loc.Cone.vacFixX_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:39:13.662965+00:00
-- url     : https://prove2.me/theorems/769aa0fa-5f7a-5786-8196-e27e600d02b0
-- title:
--   Cone: vac Fix X of
-- statement:
--   The Cone construction uses the vac Fix X of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/PresOfHat.lean#L75-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/PresOfHat.lean#L75-L206

import Definitions.hex_5d.hex_cd.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_StarMemSchA
import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_14.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryDoubledBlockDiagOne
import Definitions.hex_88.hex_e4.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_PresOfHat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.LatVac
open PositivityTheory.ThK PositivityTheory.ThK.Vac PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locrep Vf

theorem PositivityTheory.ThKG.Loc.Cone.vacFixX_of (hSt : GlobalTheory.ThK.StabEx) : VacFixX := by sorry
