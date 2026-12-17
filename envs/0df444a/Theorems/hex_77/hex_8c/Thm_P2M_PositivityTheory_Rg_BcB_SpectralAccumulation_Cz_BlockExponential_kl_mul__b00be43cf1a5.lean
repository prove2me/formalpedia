-- Prove2me | Theorems.hex_77.hex_8c.Thm_P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockExponential_kl_mul__b00be43cf1a5
-- name    : P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockExponential_kl_mul__b00be43cf1a5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:58:29.077114+00:00
-- url     : https://prove2.me/theorems/778c3f7d-14d8-58d5-862a-6869d85d3234
-- title:
--   P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Block Exponential kl mul  b00be43cf1a5: P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Block Exponential kl mul  b00be43cf1a5
-- statement:
--   The P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Block Exponential kl mul  b00be43cf1a5 construction uses the P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Block Exponential kl mul  b00be43cf1a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PBlocksExp.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PBlocksExp.lean#L56-L58

import Definitions.hex_b2.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksDefs
import Definitions.hex_db.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpFin
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_90.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_CommonEigenvectors_KillPoly
import Definitions.hex_cf.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_DiagonalInfinityValues_InfGLValDiag
import Definitions.hex_6f.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SquareIntegrableCovers_SetLIntegralLeOfCover
import Definitions.hex_6d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOfIsAutFormTotallyComplex
import Definitions.hex_51.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericFiniteByInduction
import Definitions.hex_e8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFiniteFormsGLSingleCharSpanMem
import Definitions.hex_aa.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PExpFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockExponential
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockExponential_kl_mul__b00be43cf1a5 {r : ℕ} {s : ℝ} {p q : ℂ[X]} {F : GA E N → ℂ} (h : Kl r s q F) : Kl r s (p * q) F := by sorry

alias «PositivityTheory».«Rg».«BcB».«SpectralAccumulation».«Cz».«BlockExponential».«kl_mul'» := P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockExponential_kl_mul__b00be43cf1a5
