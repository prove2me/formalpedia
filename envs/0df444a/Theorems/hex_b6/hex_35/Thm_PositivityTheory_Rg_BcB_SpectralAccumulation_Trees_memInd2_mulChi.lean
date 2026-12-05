-- Prove2me | Theorems.hex_b6.hex_35.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_memInd2_mulChi
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.memInd2_mulChi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:00:05.216653+00:00
-- url     : https://prove2.me/theorems/b6351668-f65b-55d9-9dc1-f87cf7a32364
-- title:
--   Trees: mem Ind2 mul Chi
-- statement:
--   The Trees construction uses the mem Ind2 mul Chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TensorOperatorTrees/TwShift.lean#L41-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TensorOperatorTrees/TwShift.lean#L41-L58

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_bd.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TwShift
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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.ParabolicProjection
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.memInd2_mulChi {r s : ℕ} {A A' : Submodule ℂ (Sm E r)} {B B' : Submodule ℂ (Sm E s)} (z : ℂ)
    (hA : ∀ ψ ∈ A, mulChi r (Model.absC E z) ψ ∈ A') (hB : ∀ ψ ∈ B, mulChi s (Model.absC E z) ψ ∈ B')
    {φ : Sm E (r + s)} (h : MemInd2 A B φ) : MemInd2 A' B' (mulChi (r + s) (Model.absC E z) φ) := by sorry
