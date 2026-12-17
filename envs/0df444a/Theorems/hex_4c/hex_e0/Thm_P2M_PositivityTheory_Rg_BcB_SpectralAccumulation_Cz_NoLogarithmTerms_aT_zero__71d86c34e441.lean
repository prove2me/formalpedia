-- Prove2me | Theorems.hex_4c.hex_e0.Thm_P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_aT_zero__71d86c34e441
-- name    : P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_aT_zero__71d86c34e441
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:01:12.317076+00:00
-- url     : https://prove2.me/theorems/4ce06cb9-5d45-50f8-8f09-3f5aecf2dfe9
-- title:
--   P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz No Logarithm Terms a T zero  71d86c34e441: P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz No Logarithm Terms a T zero  71d86c34e441
-- statement:
--   The P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz No Logarithm Terms a T zero  71d86c34e441 construction uses the P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz No Logarithm Terms a T zero  71d86c34e441 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PNoLog.lean#L305-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PNoLog.lean#L305-L306

import Definitions.hex_6f.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PNoLogLie
import Definitions.hex_10.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PNoLogOde
import Definitions.hex_e9.hex_e2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PNoLogQ
import Definitions.hex_a5.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PSepFacB
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_72.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermTranslateFormulaStatement
import Definitions.hex_40.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAutomorphicCriterionStatement
import Definitions.hex_79.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuantumDeterminantPolynomialCoefficientsStatement
import Definitions.hex_ee.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliOperatorsCommuteStatement
import Definitions.hex_b9.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PNoLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs MeasureTheory
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.NoLogarithmTerms
open SepFac
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
variable (r s : ℕ) (m : (E →+* ℂ) → Multiset ℂ)

theorem P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_aT_zero__71d86c34e441 (N : ℕ) : aT E N r 0 = 1 := by sorry

alias «PositivityTheory».«Rg».«BcB».«SpectralAccumulation».«Cz».«NoLogarithmTerms».«aT_zero'» := P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_aT_zero__71d86c34e441
