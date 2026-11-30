-- Prove2me | Theorems.hex_ce.hex_84.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_continuous_sJ
-- name    : Formalism.L2.SG.Pf.NcReal.JX.EC.continuous_sJ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T14:21:10.172782+00:00
-- url     : https://prove2.me/theorems/ce84a3ab-0804-53d8-9c88-f23e94aa14ce
-- title:
--   EC: continuous s J
-- statement:
--   The EC construction uses the continuous s J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXECPfB.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXECPfB.lean#L52-L53

import Definitions.hex_c5.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfA
import Definitions.hex_54.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.EC
open Formalism.QuantumDeterminants WlocSk.NB
open Formalism.MainNotions.BridgeCSB (Fil lieN dg)
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.NcReal.JX.EC.continuous_sJ : Continuous (sJ (k := k) (r := r)) := by sorry
