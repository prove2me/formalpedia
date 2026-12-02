-- Prove2me | Theorems.hex_a8.hex_05.Thm_Formalism_L2_SG_LsDatumA_modSide0L
-- name    : Formalism.L2.SG.LsDatumA.modSide0L
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:38:59.156124+00:00
-- url     : https://prove2.me/theorems/a8050c0c-8e1f-5835-b7f2-51120961e60b
-- title:
--   Ls Datum A: mod Side0 L
-- statement:
--   The Ls Datum A construction uses the mod Side0 L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ModSideUL.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ModSideUL.lean#L6-L7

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

theorem Formalism.L2.SG.LsDatumA.modSide0L : Formalism.MainNotions.ThinScalesBound.AllLoc (fun M => ∀ r n : ℕ, ModSide0 M r n false) := by sorry
