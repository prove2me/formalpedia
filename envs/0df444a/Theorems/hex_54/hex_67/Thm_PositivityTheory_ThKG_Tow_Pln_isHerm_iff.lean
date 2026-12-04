-- Prove2me | Theorems.hex_54.hex_67.Thm_PositivityTheory_ThKG_Tow_Pln_isHerm_iff
-- name    : PositivityTheory.ThKG.Tow.Pln.isHerm_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:30:33.726231+00:00
-- url     : https://prove2.me/theorems/5467aee0-9217-5011-bb55-960f1ceebafc
-- title:
--   Pln: is Herm iff
-- statement:
--   The Pln construction uses the is Herm iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/PlaneMain.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/PlaneMain.lean#L138-L140

import Definitions.hex_ed.hex_0f.Def_Development_WeilBound_ThetaLifts_TowerModels_PlanePair
import Definitions.hex_a1.hex_8d.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneIso
import Definitions.hex_cb.hex_8d.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneBas
import Definitions.hex_4f.hex_db.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneComp
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramified
import Definitions.hex_1f.hex_1e.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.ThKG.Tow.Pln
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKG.Tow.Pln.isHerm_iff {B : Base F E} {n : ℕ} {X : Spc F E n} {r s : ℕ} : X.IsHerm σ B r s ↔ IsEps σ B 1 1 (intE E) X r s := by sorry
