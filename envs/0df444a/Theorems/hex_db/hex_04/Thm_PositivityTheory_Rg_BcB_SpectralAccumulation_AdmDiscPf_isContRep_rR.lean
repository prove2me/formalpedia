-- Prove2me | Theorems.hex_db.hex_04.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_AdmDiscPf_isContRep_rR
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf.isContRep_rR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-11T05:54:54.416375+00:00
-- url     : https://prove2.me/theorems/db04196b-6c30-588c-8d18-8920c0d9ed46
-- title:
--   Adm Disc Pf: is Cont Rep r R
-- statement:
--   The Adm Disc Pf construction uses the is Cont Rep r R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/ContinuousAdmissibleReps/AdmissibleDiscreteSpaces.lean#L84-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/ContinuousAdmissibleReps/AdmissibleDiscreteSpaces.lean#L84-L101

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_31.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAdm
import Definitions.hex_8e.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_ContinuousAdmissibleReps_AdmissibleDiscreteSpaces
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

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf.isContRep_rR (U : Submodule ℂ (Kinf E n → ℂ)) (hU : ∀ u ∈ U, ∀ k, (fun x => u (x * k)) ∈ U)
    (hc : ∀ u ∈ U, Continuous u) [FiniteDimensional ℂ U] : GlobalTheory.Published.AutFin.IsContRep (rR U hU) := by sorry
