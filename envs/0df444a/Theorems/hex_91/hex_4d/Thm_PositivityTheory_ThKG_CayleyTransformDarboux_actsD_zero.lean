-- Prove2me | Theorems.hex_91.hex_4d.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_actsD_zero
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.actsD_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:13:50.64048+00:00
-- url     : https://prove2.me/theorems/914d5a94-db20-57e3-a8c3-fd0193f89404
-- title:
--   Cayley Transform Darboux: acts D zero
-- statement:
--   The Cayley Transform Darboux construction uses the acts D zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/PiInfUnitNe.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/PiInfUnitNe.lean#L109-L114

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKG.CayleyTransformDarboux.actsD_zero {κ κ' : Type} [Fintype κ] {G : Type} [Monoid G] (om : G →* Module.End ℂ ((κ → AF F) → ℂ)) (g : ℝ → G) :
    ActsD (evI F) (fun t => om (g t)) (0 : SInf F κ) (0 : SInf F κ) := by sorry
