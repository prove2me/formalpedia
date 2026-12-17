-- Prove2me | Theorems.hex_5c.hex_5c.Thm_P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_aT_add__44d23b8dddc3
-- name    : P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_aT_add__44d23b8dddc3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T05:51:47.130135+00:00
-- url     : https://prove2.me/theorems/5c5ced41-dc54-507e-9e5c-760a0ee3f0b1
-- title:
--   P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz No Logarithm Terms a T add  44d23b8dddc3: P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz No Logarithm Terms a T add  44d23b8dddc3
-- statement:
--   The P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz No Logarithm Terms a T add  44d23b8dddc3 construction uses the P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz No Logarithm Terms a T add  44d23b8dddc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PNoLogLie.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PNoLogLie.lean#L38-L39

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

theorem P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_aT_add__44d23b8dddc3 (N r : ℕ) (s t : ℝ) : aT E N r (s + t) = aT E N r s * aT E N r t := by sorry

alias «PositivityTheory».«Rg».«BcB».«SpectralAccumulation».«Cz».«NoLogarithmTerms».«aT_add'» := P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_aT_add__44d23b8dddc3
