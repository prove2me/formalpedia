-- Prove2me | Theorems.hex_a9.hex_97.Thm_Formalism_L2_SG_Pf_PCount_intGenP_holds
-- name    : Formalism.L2.SG.Pf.PCount.intGenP_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:15:52.432208+00:00
-- url     : https://prove2.me/theorems/a9970215-a638-56e8-b2eb-b63ee5131456
-- title:
--   PCount: int Gen P holds
-- statement:
--   The PCount construction uses the int Gen P holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PcIntGen.lean#L156-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PcIntGen.lean#L156-L157

import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_3c.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcIntGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S Formalism.BasicNotions Formalism.L2.SG.TermLoc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.PCount.intGenP_holds (Zd : LocDat D) : IntGenP Zd := by sorry
