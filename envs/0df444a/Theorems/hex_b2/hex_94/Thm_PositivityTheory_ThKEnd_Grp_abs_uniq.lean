-- Prove2me | Theorems.hex_b2.hex_94.Thm_PositivityTheory_ThKEnd_Grp_abs_uniq
-- name    : PositivityTheory.ThKEnd.Grp.abs_uniq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:51:25.364164+00:00
-- url     : https://prove2.me/theorems/b2949190-cbc6-51eb-b22f-ebd7a8afe0e7
-- title:
--   Grp: abs uniq
-- statement:
--   The Grp construction uses the abs uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/ExistsAbsGt.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/ExistsAbsGt.lean#L21-L31

import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_83.hex_53.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ExistsAbsGt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

theorem PositivityTheory.ThKEnd.Grp.abs_uniq [LocallyCompactSpace G] [SecondCountableTopology G] {Γ : Subgroup G} [Countable Γ] {μ μ' : Measure G}
    [μ.IsHaarMeasure] [μ'.IsHaarMeasure] {𝓕 𝓕' : Set G} (h2 : IsFundamentalDomain Γ 𝓕 μ) (h3 : μ 𝓕 = 1)
    (k2 : IsFundamentalDomain Γ 𝓕' μ') (k3 : μ' 𝓕' = 1) {f : G → ℂ} (hf : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) :
    ∫ u in 𝓕, f u ∂μ = ∫ u in 𝓕', f u ∂μ' := by sorry
