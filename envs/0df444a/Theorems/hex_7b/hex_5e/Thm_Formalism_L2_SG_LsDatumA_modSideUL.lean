-- Prove2me | Theorems.hex_7b.hex_5e.Thm_Formalism_L2_SG_LsDatumA_modSideUL
-- name    : Formalism.L2.SG.LsDatumA.modSideUL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:48:44.307264+00:00
-- url     : https://prove2.me/theorems/7b5eb437-0018-4e6a-b23e-bbb4cf64081a
-- title:
--   Ls Datum A: mod Side UL
-- statement:
--   The Ls Datum A construction uses the mod Side UL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ModSideUL.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ModSideUL.lean#L9-L10

import Definitions.hex_5e.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_LocalCountZeroLocalHolds
import Definitions.hex_3c.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_LocCntUL
import Definitions.hex_38.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ModSideUL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA

theorem Formalism.L2.SG.LsDatumA.modSideUL : Formalism.MainNotions.ThinScalesBound.AllLoc (fun M => ∀ r n : ℕ, ModSideU M r n false) := by sorry
