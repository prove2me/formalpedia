-- Prove2me | Theorems.hex_ae.hex_0f.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_AdmDiscPf_lI_left
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf.lI_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:22:52.774489+00:00
-- url     : https://prove2.me/theorems/ae0f7bdd-baa9-50a9-8f1c-bfd6199bad2a
-- title:
--   Adm Disc Pf: l I left
-- statement:
--   The Adm Disc Pf construction uses the l I left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/ContinuousAdmissibleReps/AdmissibleDiscreteSpaces.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/ContinuousAdmissibleReps/AdmissibleDiscreteSpaces.lean#L31-L33

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_31.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAdm
import Definitions.hex_8e.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_ContinuousAdmissibleReps_AdmissibleDiscreteSpaces
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.LevelTypeProj PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf
variable {E : Type} [Field E] {n : ℕ}

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf.lI_left {X : Submodule ℂ (Kinf E n → ℂ)} {w : Kinf E n → ℂ} (hw : w ∈ lI X) (k₁ : Kinf E n) :
    (fun k => w (k₁ * k)) ∈ lI X := by sorry
