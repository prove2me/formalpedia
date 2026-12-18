-- Prove2me | Theorems.hex_56.hex_20.Thm_PositivityTheory_PfSWUS_siegel_weil_schrodinger_of_generation
-- name    : PositivityTheory.PfSWUS.siegel_weil_schrodinger_of_generation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:27:22.805153+00:00
-- url     : https://prove2.me/theorems/56200e9c-8568-5182-8cfa-72ec01aa1c76
-- title:
--   Pf SWUS: siegel weil schrodinger of generation
-- statement:
--   The Pf SWUS construction uses the siegel weil schrodinger of generation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/SiegelWeilSchrodingerOfGeneration.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/SiegelWeilSchrodingerOfGeneration.lean#L10-L14

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_SiegelWeilSchrodingerOfLocal
import Definitions.hex_1e.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Top7
import Definitions.hex_9c.hex_e7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_SiegelWeilSchrodingerOfGeneration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.PfSWUS
open PositivityTheory.Rg.Sw.Glob

theorem PositivityTheory.PfSWUS.siegel_weil_schrodinger_of_generation (hGA : GenA) (hId : GIdil) (hG : PositivityTheory.SiegelWeilFormula.Gen.WhitGenLt) :
    GlobalTheory.Published.SiegelWeilUnitarySchrodingerLit := by sorry
