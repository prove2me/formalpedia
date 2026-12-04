-- Prove2me | Theorems.hex_ca.hex_0f.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_exists_subseq_const
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.exists_subseq_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:00:25.322593+00:00
-- url     : https://prove2.me/theorems/ca0f0f74-da2d-5adb-9ad1-726564f16082
-- title:
--   Lim5: exists subseq const
-- statement:
--   The Lim5 construction uses the exists subseq const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TwistStripLimits/LengthTwistsOfStrip.lean#L139-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TwistStripLimits/LengthTwistsOfStrip.lean#L139-L151

import Definitions.hex_28.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_c4.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_LengthTwistsOfStrip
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
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {N : ℕ}

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.exists_subseq_const {α : Type*} {S : Set α} (hS : S.Finite) (f : ℕ → α) (hf : ∀ k, f k ∈ S) :
    ∃ a ∈ S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, f (ψ k) = a := by sorry
