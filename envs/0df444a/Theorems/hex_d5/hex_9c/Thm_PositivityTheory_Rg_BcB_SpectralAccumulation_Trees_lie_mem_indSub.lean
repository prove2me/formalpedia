-- Prove2me | Theorems.hex_d5.hex_9c.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_lie_mem_indSub
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.lie_mem_indSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T08:19:33.314404+00:00
-- url     : https://prove2.me/theorems/d59cd9b6-cbba-5cc0-9e53-05f4f49188de
-- title:
--   Trees: lie mem ind Sub
-- statement:
--   The Trees construction uses the lie mem ind Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TensorOperatorTrees/TrStable.lean#L61-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TensorOperatorTrees/TrStable.lean#L61-L87

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_38.hex_cf.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAut
import Definitions.hex_05.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TrStable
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
open PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap PositivityTheory.Rg.Rs.InducedTensorMap.Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r s : ℕ}

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.lie_mem_indSub {U₁ : Submodule ℂ (Sm E r)} {U₂ : Submodule ℂ (Sm E s)} (hU₁ : IsStable U₁)
    (hU₂ : IsStable U₂) {F : Sm E (r + s)} (hF : F ∈ indSub U₁ U₂) (hK : F ∈ finVec (cptRep E (r + s)))
    (X : Lie E (r + s)) : lie E (r + s) X F ∈ indSub U₁ U₂ := by sorry
