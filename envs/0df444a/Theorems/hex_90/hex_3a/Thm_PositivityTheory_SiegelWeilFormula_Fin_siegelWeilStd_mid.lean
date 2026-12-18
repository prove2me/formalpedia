-- Prove2me | Theorems.hex_90.hex_3a.Thm_PositivityTheory_SiegelWeilFormula_Fin_siegelWeilStd_mid
-- name    : PositivityTheory.SiegelWeilFormula.Fin.siegelWeilStd_mid
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:58.22967+00:00
-- url     : https://prove2.me/theorems/903a9ff2-fb0a-57e3-b1ca-f89e1451a528
-- title:
--   Fin: siegel Weil Std mid
-- statement:
--   The Fin construction uses the siegel Weil Std mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilStandard/SiegelWeilStdMid.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilStandard/SiegelWeilStdMid.lean#L16-L20

import Definitions.hex_80.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilStandard_SiegelWeilStdOf
import Definitions.hex_6c.hex_38.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_GoodSigPq
import Definitions.hex_1c.hex_f6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_PolyKFinOf
import Definitions.hex_70.hex_dc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_GIdilFull
import Definitions.hex_a2.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DarbouxCharts_BorelTup
import Definitions.hex_2e.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolLeadB
import Definitions.hex_0e.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilStandard_SiegelWeilStdMid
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

theorem PositivityTheory.SiegelWeilFormula.Fin.siegelWeilStd_mid (hW : TWeyl) (hKP : KFinPoly) (hLD : LDEx) (hCT : CTSplit) : SiegelWeilStd := by sorry
