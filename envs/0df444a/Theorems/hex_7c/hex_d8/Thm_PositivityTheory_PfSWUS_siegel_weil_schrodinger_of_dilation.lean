-- Prove2me | Theorems.hex_7c.hex_d8.Thm_PositivityTheory_PfSWUS_siegel_weil_schrodinger_of_dilation
-- name    : PositivityTheory.PfSWUS.siegel_weil_schrodinger_of_dilation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:10:24.553048+00:00
-- url     : https://prove2.me/theorems/7cd83967-d416-54b6-a5b9-3d2bfb36fa62
-- title:
--   Pf SWUS: siegel weil schrodinger of dilation
-- statement:
--   The Pf SWUS construction uses the siegel weil schrodinger of dilation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/SiegelWeilSchrodingerOfDilation.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/SiegelWeilSchrodingerOfDilation.lean#L8-L9

import Definitions.hex_9c.hex_e7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_SiegelWeilSchrodingerOfGeneration
import Definitions.hex_35.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_WhitGenLt
import Definitions.hex_ae.hex_f7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_SiegelWeilSchrodingerOfDilation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.PfSWUS
open PositivityTheory.Rg.Sw.Glob

theorem PositivityTheory.PfSWUS.siegel_weil_schrodinger_of_dilation (hGA : GenA) (hId : GIdil) : GlobalTheory.Published.SiegelWeilUnitarySchrodingerLit := by sorry
