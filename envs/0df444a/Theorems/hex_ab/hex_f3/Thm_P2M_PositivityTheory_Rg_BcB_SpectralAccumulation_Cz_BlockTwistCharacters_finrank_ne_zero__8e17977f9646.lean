-- Prove2me | Theorems.hex_ab.hex_f3.Thm_P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockTwistCharacters_finrank_ne_zero__8e17977f9646
-- name    : P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockTwistCharacters_finrank_ne_zero__8e17977f9646
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:36.508038+00:00
-- url     : https://prove2.me/theorems/abf3076a-df57-5f59-a788-9c1209636feb
-- title:
--   P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Block Twist Characters finrank ne zero  8e17977f9646: P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Block Twist Characters finrank ne
-- statement:
--   The P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Block Twist Characters finrank ne zero  8e17977f9646 construction uses the P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz Block Twist Characters finrank ne zero  8e17977f9646 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PBlocksTwCent.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PBlocksTwCent.lean#L29-L31

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_a7.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpTwA
import Definitions.hex_36.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksTwCent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockTwistCharacters
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
omit [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockTwistCharacters_finrank_ne_zero__8e17977f9646 : (Module.finrank ℚ E : ℝ) ≠ 0 := by sorry

alias «PositivityTheory».«Rg».«BcB».«SpectralAccumulation».«Cz».«BlockTwistCharacters».«finrank_ne_zero'» := P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockTwistCharacters_finrank_ne_zero__8e17977f9646
