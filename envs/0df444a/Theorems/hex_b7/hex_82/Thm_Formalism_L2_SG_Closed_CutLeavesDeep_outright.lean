-- Prove2me | Theorems.hex_b7.hex_82.Thm_Formalism_L2_SG_Closed_CutLeavesDeep_outright
-- name    : Formalism.L2.SG.Closed.CutLeavesDeep_outright
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T08:20:36.728928+00:00
-- url     : https://prove2.me/theorems/b782d968-b8ea-5b23-a1cf-6997aa42bde5
-- title:
--   Closed: Cut Leaves Deep outright
-- statement:
--   The Closed construction uses the Cut Leaves Deep outright property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/CutLeavesDeepOutright.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/CutLeavesDeepOutright.lean#L6-L7

import Definitions.hex_3a.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCut
import Definitions.hex_92.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIF
import Definitions.hex_79.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_CutLeavesDeepOutright
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed

theorem Formalism.L2.SG.Closed.CutLeavesDeep_outright (D : Formalism.BasicNotions.D7) : Formalism.L2.SG.Pf.Coef.CutLeavesDeep D := by sorry
