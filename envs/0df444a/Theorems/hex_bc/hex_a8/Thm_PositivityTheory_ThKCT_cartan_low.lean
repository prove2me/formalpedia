-- Prove2me | Theorems.hex_bc.hex_a8.Thm_PositivityTheory_ThKCT_cartan_low
-- name    : PositivityTheory.ThKCT.cartan_low
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:20:17.313992+00:00
-- url     : https://prove2.me/theorems/bca86dda-2bdf-5ab6-9b73-955297e68f5b
-- title:
--   Th KCT: cartan low
-- statement:
--   The Th KCT construction uses the cartan low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/SplitLatMap.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/SplitLatMap.lean#L14-L28

import Definitions.hex_93.hex_db.Def_Development_WeilBound_ThetaLifts_SmallCones_WittOf
import Definitions.hex_1f.hex_1e.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneMain
import Definitions.hex_0e.hex_7c.Def_Development_WeilBound_ThetaLifts_SmallCones_SplitLatMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Fr PositivityTheory.ThKG.Tow.Pln
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKCT.cartan_low {n n₁ : ℕ} {M θ : Matrix (Fin n) (Fin n) ℂ} {θ₁ : Matrix (Fin n₁) (Fin n₁) ℂ}
    {ι : Matrix (Fin n) (Fin n₁) ℂ} {P : Matrix (Fin n₁) (Fin n) ℂ} (hP : P * ι = 1) (h : IsCartan M θ) (e : θ * ι = ι * θ₁) :
    IsCartan (ιᵀ * M * ι.map star) θ₁ := by sorry
