-- Prove2me | Theorems.hex_cd.hex_ca.Thm_PositivityTheory_ThKEnd_Grp_ct_conj
-- name    : PositivityTheory.ThKEnd.Grp.ct_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:51:28.85249+00:00
-- url     : https://prove2.me/theorems/cdcaf5b7-c4a5-531c-b99c-749e4e5e9160
-- title:
--   Grp: ct conj
-- statement:
--   The Grp construction uses the ct conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/ExistsAbsGt.lean#L132-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/ExistsAbsGt.lean#L132-L141

import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_83.hex_53.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ExistsAbsGt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Tow.Levi
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}

theorem PositivityTheory.ThKEnd.Grp.ct_conj {d₂ : ℕ} {H₂ : Plane E d d₂} {γ : UA σ W.J} (hγ : γ ∈ ratU σ W.J)
    (hN : ∀ u, u ∈ unip σ W H₂ ↔ γ * u * γ⁻¹ ∈ unip σ W H) {f c : UA σ W.J → ℂ} (hf : IsAut f) (hc : IsCT H₂ f c) :
    IsCT H f fun h => c (γ⁻¹ * h) := by sorry
