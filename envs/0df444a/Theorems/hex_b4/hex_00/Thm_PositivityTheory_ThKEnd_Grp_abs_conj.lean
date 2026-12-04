-- Prove2me | Theorems.hex_b4.hex_00.Thm_PositivityTheory_ThKEnd_Grp_abs_conj
-- name    : PositivityTheory.ThKEnd.Grp.abs_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:50:12.403836+00:00
-- url     : https://prove2.me/theorems/b400eead-b89f-5eee-9dd3-28755851c011
-- title:
--   Grp: abs conj
-- statement:
--   The Grp construction uses the abs conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/ExistsAbsGt.lean#L33-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/ExistsAbsGt.lean#L33-L57

import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_83.hex_53.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ExistsAbsGt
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

theorem PositivityTheory.ThKEnd.Grp.abs_conj {Γ N N₂ : Subgroup G} {γ : G} (hγ : γ ∈ Γ) (hN : ∀ u, u ∈ N₂ ↔ γ * u * γ⁻¹ ∈ N) (μ : Measure N) (𝓕 : Set N)
    [μ.IsHaarMeasure] (h2 : IsFundamentalDomain (Γ.subgroupOf N) 𝓕 μ) : ∃ (μ₂ : Measure N₂) (𝓕₂ : Set N₂), μ₂.IsHaarMeasure ∧
      IsFundamentalDomain (Γ.subgroupOf N₂) 𝓕₂ μ₂ ∧ μ₂ 𝓕₂ = μ 𝓕 ∧
      ∀ f : G → ℂ, ∫ u in 𝓕₂, f (γ * u.1 * γ⁻¹) ∂μ₂ = ∫ u in 𝓕, f u.1 ∂μ := by sorry
