-- Prove2me | Theorems.hex_ce.hex_4d.Thm_Formalism_L2_SG_Pf_PCount_qE_isUnit
-- name    : Formalism.L2.SG.Pf.PCount.qE_isUnit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:41:43.987802+00:00
-- url     : https://prove2.me/theorems/ce4de7ed-5a8f-57a3-8c2d-3096c5090c3c
-- title:
--   PCount: q E is Unit
-- statement:
--   The PCount construction uses the q E is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCountOfShUnit.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCountOfShUnit.lean#L76-L81

import Definitions.hex_c7.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfModUnits
import Definitions.hex_49.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfShUnit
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
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.PCount.qE_isUnit (p : PlF D) : IsUnit (qE p) := by sorry
