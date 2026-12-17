-- Prove2me | Theorems.hex_74.hex_fd.Thm_PositivityTheory_PfSWUS_whitGenLt
-- name    : PositivityTheory.PfSWUS.whitGenLt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:08:49.986646+00:00
-- url     : https://prove2.me/theorems/74fd043f-a2b9-5c83-be96-a21d4ba49346
-- title:
--   Pf SWUS: whit Gen Lt
-- statement:
--   The Pf SWUS construction uses the whit Gen Lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/WhitGenLt.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/WhitGenLt.lean#L13-L15

import Definitions.hex_54.hex_1d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_WXMain
import Definitions.hex_2d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_LocFin2
import Definitions.hex_30.hex_f2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_UnrWhitOf
import Definitions.hex_ac.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_CpowProdOfReal
import Definitions.hex_96.hex_34.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_FactorCore
import Definitions.hex_31.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_Imports
import Definitions.hex_44.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_ChapterTop
import Definitions.hex_35.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_WhitGenLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.PfSWUS
open PositivityTheory.SiegelWeilFormula

theorem PositivityTheory.PfSWUS.whitGenLt : PositivityTheory.SiegelWeilFormula.Gen.WhitGenLt := by sorry
