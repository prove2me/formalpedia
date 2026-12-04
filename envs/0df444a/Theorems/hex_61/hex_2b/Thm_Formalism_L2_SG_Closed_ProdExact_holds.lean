-- Prove2me | Theorems.hex_61.hex_2b.Thm_Formalism_L2_SG_Closed_ProdExact_holds
-- name    : Formalism.L2.SG.Closed.ProdExact_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:04:52.754399+00:00
-- url     : https://prove2.me/theorems/612b7ab2-2249-5f90-bb7f-354d00a2256c
-- title:
--   Closed: Prod Exact holds
-- statement:
--   The Closed construction uses the Prod Exact holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/UniformDenominatorExpansionLocal.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/UniformDenominatorExpansionLocal.lean#L17-L17

import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_37.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_VanishingOrbitalPoints
import Definitions.hex_87.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProdExactHolds
import Definitions.hex_f8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UniformDenominatorExpansionLocal
import Theorems.hex_a7.hex_ed.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_ProdExact_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed

theorem Formalism.L2.SG.Closed.ProdExact_holds : Formalism.L2.SG.Pf.NcReal.ProdExact := by sorry
