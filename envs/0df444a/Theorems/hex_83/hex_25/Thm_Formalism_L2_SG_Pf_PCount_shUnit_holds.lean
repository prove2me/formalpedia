-- Prove2me | Theorems.hex_83.hex_25.Thm_Formalism_L2_SG_Pf_PCount_shUnit_holds
-- name    : Formalism.L2.SG.Pf.PCount.shUnit_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:35:13.402774+00:00
-- url     : https://prove2.me/theorems/83255d0c-640e-581e-83e0-3a71dc4e6347
-- title:
--   PCount: sh Unit holds
-- statement:
--   The PCount construction uses the sh Unit holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCountOfIntegral.lean#L9-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCountOfIntegral.lean#L9-L41

import Definitions.hex_49.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfShUnit
import Definitions.hex_13.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc

theorem Formalism.L2.SG.Pf.PCount.shUnit_holds (D : Formalism.BasicNotions.D7) : ShUnit D := by sorry
