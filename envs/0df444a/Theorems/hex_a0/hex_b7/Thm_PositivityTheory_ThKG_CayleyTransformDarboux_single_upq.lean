-- Prove2me | Theorems.hex_a0.hex_b7.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_single_upq
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.single_upq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:13:53.911327+00:00
-- url     : https://prove2.me/theorems/a0b70501-22b5-5cd7-97bc-c6be3bb95fb7
-- title:
--   Cayley Transform Darboux: single upq
-- statement:
--   The Cayley Transform Darboux construction uses the single upq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/PiInfUnitNe.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/PiInfUnitNe.lean#L55-L59

import Definitions.hex_1b.hex_f9.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ParZero
import Definitions.hex_60.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLM
import Definitions.hex_97.hex_7b.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_PiInfUnitNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open FockH1Action (Mat Ix fockAct1 fockAct2 cPair)
open Formalism.BasicNotions.TH (upq Jm)
open PositivityTheory.KReal ReciprocityTheory.ChartRestriction.G.ThK.Real
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux

theorem PositivityTheory.ThKG.CayleyTransformDarboux.single_upq {ι : Type} [DecidableEq ι] {r s : ℕ} (w : ι) {Y : Mat r s} (h : Y ∈ upq r s) (i : ι) :
    (Pi.single w Y : ι → Mat r s) i ∈ upq r s := by sorry
