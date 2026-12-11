-- Prove2me | Theorems.hex_6b.hex_e6.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_AdmDiscPf_le_rS
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf.le_rS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-11T05:48:28.126483+00:00
-- url     : https://prove2.me/theorems/6be6698e-e689-5958-b9f7-5b201b87165b
-- title:
--   Adm Disc Pf: le r S
-- statement:
--   The Adm Disc Pf construction uses the le r S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/ContinuousAdmissibleReps/AdmissibleDiscreteSpaces.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/ContinuousAdmissibleReps/AdmissibleDiscreteSpaces.lean#L38-L39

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

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf.le_rS (X : Submodule ℂ (Kinf E n → ℂ)) : X ≤ rS X := by sorry
