-- Prove2me | Theorems.hex_78.hex_6e.Thm_GlobalTheory_CompanionTheory_LocGL_socleOne
-- name    : GlobalTheory.CompanionTheory.LocGL.socleOne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:44:24.795862+00:00
-- url     : https://prove2.me/theorems/786eac0c-e654-547f-8b85-f958810e0de7
-- title:
--   Loc GL: socle One
-- statement:
--   The Loc GL construction uses the socle One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSocleProdIrrCongr.lean#L21-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSocleProdIrrCongr.lean#L21-L37

import Mathlib
import Definitions.hex_6b.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_SatakeSocle_SocleOne
import Definitions.hex_4d.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_Outright
import Definitions.hex_3f.hex_e1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_ExhaustionOfThree
import Definitions.hex_55.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnitaryDualGLOfTwo
import Definitions.hex_a3.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOrderedFormSingleRev
import Definitions.hex_5a.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLSegSingle
import Definitions.hex_38.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSocleProdIrrCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGL

theorem GlobalTheory.CompanionTheory.LocGL.socleOne : PositivityTheory.SphericalProduct.SocleOne := by sorry
