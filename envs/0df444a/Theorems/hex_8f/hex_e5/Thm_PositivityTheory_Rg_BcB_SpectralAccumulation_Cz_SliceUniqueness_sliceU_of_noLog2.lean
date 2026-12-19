-- Prove2me | Theorems.hex_8f.hex_e5.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_SliceUniqueness_sliceU_of_noLog2
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.SliceUniqueness.sliceU_of_noLog2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:36:11.796642+00:00
-- url     : https://prove2.me/theorems/8fe5ed14-3b04-5077-b81a-9692f839e025
-- title:
--   Slice Uniqueness: slice U of no Log2
-- statement:
--   The Slice Uniqueness construction uses the slice U of no Log2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/SliceUOfNoLog2.lean#L16-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/SliceUOfNoLog2.lean#L16-L160

import Definitions.hex_71.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PNoLogSt
import Definitions.hex_bb.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PSliceUA
import Definitions.hex_d6.hex_31.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_ExpChar
import Definitions.hex_85.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSlice
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_cf.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_DiagonalInfinityValues_InfGLValDiag
import Definitions.hex_2a.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SliceUOfNoLog2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.SliceUniqueness
open LieSumUnipotentSlice PositivityTheory.Rg.Rs.SliceClasses

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.SliceUniqueness.sliceU_of_noLog2 (hNL : NoLog) : SliceU := by sorry
