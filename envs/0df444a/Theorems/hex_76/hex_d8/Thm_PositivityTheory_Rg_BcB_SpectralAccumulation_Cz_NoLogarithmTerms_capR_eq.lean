-- Prove2me | Theorems.hex_76.hex_d8.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_capR_eq
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.NoLogarithmTerms.capR_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:33:21.727834+00:00
-- url     : https://prove2.me/theorems/76d82bc7-a32b-5e6c-a772-5b69eb755d7f
-- title:
--   No Logarithm Terms: cap R eq
-- statement:
--   The No Logarithm Terms construction uses the cap R eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PNoLog.lean#L102-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PNoLog.lean#L102-L102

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

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.NoLogarithmTerms.capR_eq (τ : E →+* ℂ) (u : ℂ) : capR r s τ u = Formalism.REAL.qdet (X1 r s τ) (u + ((r : ℂ) - 1) / 2) := by sorry
