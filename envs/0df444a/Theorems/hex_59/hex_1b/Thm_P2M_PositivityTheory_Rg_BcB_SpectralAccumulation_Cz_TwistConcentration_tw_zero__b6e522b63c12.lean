-- Prove2me | Theorems.hex_59.hex_1b.Thm_P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_TwistConcentration_tw_zero__b6e522b63c12
-- name    : P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_TwistConcentration_tw_zero__b6e522b63c12
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:25.31021+00:00
-- url     : https://prove2.me/theorems/591bdf08-5ec3-5171-8ebd-31a9edc6cae2
-- title:
--   P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Twist Concentration tw zero  b6e522b63c12: P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Twist Concentration tw zero  b6e522b63c12
-- statement:
--   The P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Twist Concentration tw zero  b6e522b63c12 construction uses the P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Twist Concentration tw zero  b6e522b63c12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PTwConc.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PTwConc.lean#L59-L66

import Definitions.hex_f6.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SplitInv
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_bd.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TwShift
import Definitions.hex_10.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTwConc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin GlobalTheory.SmGL PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.TwistConcentration
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_TwistConcentration_tw_zero__b6e522b63c12 {n : ℕ} (V : Submodule ℂ (Sm E n)) : tw V 0 = V := by sorry

alias «PositivityTheory».«Rg».«BcB».«SpectralAccumulation».«Cz».«TwistConcentration».«tw_zero'» := P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_TwistConcentration_tw_zero__b6e522b63c12
