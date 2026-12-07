-- Prove2me | Theorems.hex_81.hex_0f.Thm_PositivityTheory_ThKF0_Top_map_eq_of_smul
-- name    : PositivityTheory.ThKF0.Top.map_eq_of_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:58:49.91783+00:00
-- url     : https://prove2.me/theorems/810f0d18-72f4-54de-86b3-edb56cd69448
-- title:
--   Top: map eq of smul
-- statement:
--   The Top construction uses the map eq of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MapEqOfSmul.lean#L104-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MapEqOfSmul.lean#L104-L112

import Definitions.hex_d2.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvChange
import Definitions.hex_eb.hex_92.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvStmt
import Definitions.hex_ac.hex_db.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsAdaptedModelTwoPlanes
import Definitions.hex_e8.hex_c9.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EigenIntertwinerTwoPlanes
import Definitions.hex_4d.hex_06.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EigenIntertwinerSkewPlaneUnique
import Definitions.hex_68.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneHerm
import Definitions.hex_1b.hex_ac.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MapEqOfSmul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ca.hex_72.Thm_PositivityTheory_ThKF0_RealL_Test_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.ThKF0.Top
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKF0.Top.map_eq_of_smul {A C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C] {N : Submodule ℂ A}
    {e e₀ : A →ₗ[ℂ] C} {c : ℂ} (hc : c ≠ 0) (h : ∀ x ∈ N, e x = c • e₀ x) : N.map e = N.map e₀ := by sorry
