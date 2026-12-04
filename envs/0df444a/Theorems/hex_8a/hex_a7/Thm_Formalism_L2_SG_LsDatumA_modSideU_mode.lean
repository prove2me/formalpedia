-- Prove2me | Theorems.hex_8a.hex_a7.Thm_Formalism_L2_SG_LsDatumA_modSideU_mode
-- name    : Formalism.L2.SG.LsDatumA.modSideU_mode
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:58:35.014458+00:00
-- url     : https://prove2.me/theorems/8aa721da-441f-4b48-84d1-51790f0cf324
-- title:
--   Ls Datum A: mod Side U mode
-- statement:
--   The Ls Datum A construction uses the mod Side U mode property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/GlobalCountOfSplitMode.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/GlobalCountOfSplitMode.lean#L17-L22

import Definitions.hex_38.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ModSideUL
import Definitions.hex_eb.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GlobalCountOfModule
import Definitions.hex_e1.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GlobalCountOfSplitMode
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA

theorem Formalism.L2.SG.LsDatumA.modSideU_mode (hUG : ModSideUG) :
    Formalism.MainNotions.ThinScalesBound.AllLoc (fun M => ∀ r n : ℕ, ModSideU M r n M.split.isSome) := by sorry
