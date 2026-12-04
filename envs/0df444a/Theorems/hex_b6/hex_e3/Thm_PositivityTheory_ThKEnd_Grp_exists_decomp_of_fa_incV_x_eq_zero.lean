-- Prove2me | Theorems.hex_b6.hex_e3.Thm_PositivityTheory_ThKEnd_Grp_exists_decomp_of_fa_incV_x_eq_zero
-- name    : PositivityTheory.ThKEnd.Grp.exists_decomp_of_fa_incV_x_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:00:43.474689+00:00
-- url     : https://prove2.me/theorems/b6e30ae3-e3ff-5f0c-9010-86736291d6cc
-- title:
--   Grp: exists decomp of fa inc V x eq zero
-- statement:
--   The Grp construction uses the exists decomp of fa inc V x eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/IsFrPlane.lean#L131-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/IsFrPlane.lean#L131-L145

import Definitions.hex_2d.hex_b4.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ContinuousExpG
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Tow.Levi
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}

theorem PositivityTheory.ThKEnd.Grp.exists_decomp_of_fa_incV_x_eq_zero (hyx : form σ W.J H.y H.x ≠ 0) (hH : IsPlane σ H W W₁) {w : Fin d → AE F E} (hw : fa σ W.J w (incV F H.x) = 0) :
    ∃ (z : Fin d₁ → AE F E) (a : AE F E), w = incM F H.ι *ᵥ z + a • incV F H.x := by sorry
