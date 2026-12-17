-- Prove2me | Theorems.hex_7e.hex_2f.Thm_P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_aInf_add__9ee288eec7b8
-- name    : P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_aInf_add__9ee288eec7b8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:57:44.037038+00:00
-- url     : https://prove2.me/theorems/7e2ffeb2-cc69-584d-a2d8-e93d6d5aa35c
-- title:
--   P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz No Logarithm Terms a Inf add  9ee288eec7b8: P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz No Logarithm Terms a Inf add  9ee288eec7b8
-- statement:
--   The P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz No Logarithm Terms a Inf add  9ee288eec7b8 construction uses the P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz No Logarithm Terms a Inf add  9ee288eec7b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PNoLogLie.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PNoLogLie.lean#L20-L27

import Definitions.hex_71.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PNoLogSt
import Definitions.hex_da.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_CasimirOnParabolicInduction
import Definitions.hex_cf.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_DiagonalInfinityValues_InfGLValDiag
import Definitions.hex_b1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemOfQdetMem
import Definitions.hex_6f.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PNoLogLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.NoLogarithmTerms
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
omit [NumberField E] [IsTotallyComplex E]

theorem P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_aInf_add__9ee288eec7b8 (N r : ℕ) (s t : ℝ) : aInf E N r (s + t) = aInf E N r s * aInf E N r t := by sorry

alias «PositivityTheory».«Rg».«BcB».«SpectralAccumulation».«Cz».«NoLogarithmTerms».«aInf_add'» := P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_aInf_add__9ee288eec7b8
