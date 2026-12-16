-- Prove2me | Theorems.hex_65.hex_8e.Thm_PositivityTheory_SiegelWeilFormula_Fin_locInst_of
-- name    : PositivityTheory.SiegelWeilFormula.Fin.locInst_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:03:46.758114+00:00
-- url     : https://prove2.me/theorems/658e4435-351d-59af-a9b6-7b374b6ea338
-- title:
--   Fin: loc Inst of
-- statement:
--   The Fin construction uses the loc Inst of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilStandard/SiegelWeilStdMid.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilStandard/SiegelWeilStdMid.lean#L14-L14

import Definitions.hex_80.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilStandard_SiegelWeilStdOf
import Definitions.hex_6c.hex_38.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_GoodSigPq
import Definitions.hex_1c.hex_f6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_PolyKFinOf
import Definitions.hex_70.hex_dc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_GIdilFull
import Definitions.hex_a2.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DarbouxCharts_BorelTup
import Definitions.hex_2e.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolLeadB
import Definitions.hex_0e.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilStandard_SiegelWeilStdMid
import Theorems.hex_21.hex_e1.Thm_PositivityTheory_SiegelWeilFormula_KLI_locInst_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Fin

theorem PositivityTheory.SiegelWeilFormula.Fin.locInst_of (hT : TAll) : LocInst := by sorry
