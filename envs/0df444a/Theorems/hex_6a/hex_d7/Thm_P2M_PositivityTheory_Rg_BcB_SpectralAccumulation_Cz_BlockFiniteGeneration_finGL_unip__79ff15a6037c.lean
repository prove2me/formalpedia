-- Prove2me | Theorems.hex_6a.hex_d7.Thm_P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockFiniteGeneration_finGL_unip__79ff15a6037c
-- name    : P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockFiniteGeneration_finGL_unip__79ff15a6037c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:56:42.767767+00:00
-- url     : https://prove2.me/theorems/6ad7e10b-f62e-50f4-bf0b-0412eb9eee06
-- title:
--   P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Block Finite Generation fin GL unip  79ff15a6037c: P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Block Finite Generation fin GL unip
-- statement:
--   The P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Block Finite Generation fin GL unip  79ff15a6037c construction uses the P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Block Finite Generation fin GL unip  79ff15a6037c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PBlocksFgE.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PBlocksFgE.lean#L29-L38

import Definitions.hex_17.hex_c0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksFgD
import Definitions.hex_0a.hex_a0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksFgE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs GlobalTheory.SmGL
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockFiniteGeneration
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r s : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockFiniteGeneration_finGL_unip__79ff15a6037c {N k : ℕ} (x : BlockIx N k → Af E) :
    finGL E N (unip x) = unip (fun p => sFin E (x p)) := by sorry

alias «PositivityTheory».«Rg».«BcB».«SpectralAccumulation».«Cz».«BlockFiniteGeneration».«finGL_unip'» := P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockFiniteGeneration_finGL_unip__79ff15a6037c
