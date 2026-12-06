-- Prove2me | Theorems.hex_b4.hex_f0.Thm_LocalGlobalAboveLAlt_tempRes
-- name    : LocalGlobalAboveLAlt.tempRes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:43:25.850067+00:00
-- url     : https://prove2.me/theorems/b4f011e0-22ef-5e61-810a-7c86de1b8632
-- title:
--   Local Global Above LAlt: temp Res
-- statement:
--   The Local Global Above LAlt construction uses the temp Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/TemperednessTransferOfLift.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/TemperednessTransferOfLift.lean#L16-L16

import Definitions.hex_f5.hex_75.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_Bridge
import Definitions.hex_13.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceOfSubgroupStatement
import Definitions.hex_de.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroupStatement
import Definitions.hex_df.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationSymmetryStatement
import Mathlib
import Definitions.hex_b5.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationOperations
import Definitions.hex_18.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationInequalityAbelianStatement
import Definitions.hex_f5.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestrictionStatement
import Definitions.hex_40.hex_e9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransferOfLift
import Theorems.hex_86.hex_74.Thm_GlobalTheory_CompanionTheory_TempRes_tempRes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LocalGlobalAboveLAlt

theorem LocalGlobalAboveLAlt.tempRes : TempRes := by sorry
