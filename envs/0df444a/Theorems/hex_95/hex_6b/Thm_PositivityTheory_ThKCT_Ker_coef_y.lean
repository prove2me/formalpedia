-- Prove2me | Theorems.hex_95.hex_6b.Thm_PositivityTheory_ThKCT_Ker_coef_y
-- name    : PositivityTheory.ThKCT.Ker.coef_y
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:37:02.185523+00:00
-- url     : https://prove2.me/theorems/956b7d36-aa90-5961-8408-08f7cde9f86e
-- title:
--   Ker: coef y
-- statement:
--   The Ker construction uses the coef y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KerUni.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KerUni.lean#L59-L64

import Definitions.hex_c8.hex_22.Def_Development_WeilBound_ThetaLifts_SmallCones_KerGeo
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_c5.hex_2a.Def_Development_WeilBound_ThetaLifts_SmallCones_KerUni
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Ker
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.Mix
open GlobalTheory.Doubling (absE)
open Matrix (vecMulVec)
variable {R : Type} [CommRing R] {n k : ℕ} {c : R →+* R} {J : Matrix (Fin n) (Fin n) R} {ε : R} {x y : Fin n → R}
  {ι : Matrix (Fin n) (Fin k) R}
variable (h : PlaneOK c J ε x y ι)
include h

theorem PositivityTheory.ThKCT.Ker.coef_y {M : Matrix (Fin n) (Fin n) R} (hu : Mᵀ * J * M.map c = J) (hx : M *ᵥ x = x) {s t : R} {z}
    (e : M *ᵥ y = s • x + ι *ᵥ z + t • y) : t = 1 := by sorry
