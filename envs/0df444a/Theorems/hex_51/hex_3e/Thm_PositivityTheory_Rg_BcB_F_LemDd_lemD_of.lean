-- Prove2me | Theorems.hex_51.hex_3e.Thm_PositivityTheory_Rg_BcB_F_LemDd_lemD_of
-- name    : PositivityTheory.Rg.BcB.F.LemDd.lemD_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:53:08.473989+00:00
-- url     : https://prove2.me/theorems/513e78bd-1799-50ab-9787-09829c84140a
-- title:
--   Lem Dd: lem D of
-- statement:
--   The Lem Dd construction uses the lem D of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InfParts.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InfParts.lean#L24-L26

import Definitions.hex_70.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterSpaces_HasInfCharGLSpace
import Definitions.hex_01.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TreeParts
import Definitions.hex_ea.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InfParts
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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.LemDd

theorem PositivityTheory.Rg.BcB.F.LemDd.lemD_of (h1 : InfUniq) (h2 : InfParts) (h3 : InfTree) : LemD := by sorry
