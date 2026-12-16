-- Prove2me | Theorems.hex_b7.hex_12.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_emb_ind
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.emb_ind
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:11:04.231252+00:00
-- url     : https://prove2.me/theorems/b71263f5-7ff1-56db-ac0c-9427cdf36f73
-- title:
--   Trees: emb ind
-- statement:
--   The Trees construction uses the emb ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TensorOperatorTrees/TensOpMaps.lean#L59-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TensorOperatorTrees/TensOpMaps.lean#L59-L115

import Definitions.hex_05.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TrStable
import Definitions.hex_37.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TensOpMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
open PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap PositivityTheory.Rg.Rs.InducedTensorMap.Main PositivityTheory.Rg.Rs.ParabolicProjection
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r s : ℕ}

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.emb_ind {U₁ U₁' : Submodule ℂ (Sm E r)} {U₂ U₂' : Submodule ℂ (Sm E s)} {g₁ : Sm E r →ₗ[ℂ] Sm E r}
    {g₂ : Sm E s →ₗ[ℂ] Sm E s} (hU₁ : IsStable U₁) (hU₂ : IsStable U₂) (hm₁ : ∀ ψ ∈ U₁, g₁ ψ ∈ U₁')
    (hm₂ : ∀ ψ ∈ U₂, g₂ ψ ∈ U₂') (hn₁ : ∀ ψ ∈ U₁, g₁ ψ = 0 → ψ = 0) (hn₂ : ∀ ψ ∈ U₂, g₂ ψ = 0 → ψ = 0)
    (he₁ : ∀ o, ∀ ψ ∈ U₁, g₁ (act o ψ) = act o (g₁ ψ)) (he₂ : ∀ o, ∀ ψ ∈ U₂, g₂ (act o ψ) = act o (g₂ ψ)) :
    Emb (indSub U₁ U₂ ⊓ finVec (cptRep E (r + s))) (· ∈ indSub U₁' U₂' ⊓ finVec (cptRep E (r + s))) := by sorry
