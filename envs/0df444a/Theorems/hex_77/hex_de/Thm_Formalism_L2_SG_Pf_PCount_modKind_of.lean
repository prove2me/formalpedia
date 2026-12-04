-- Prove2me | Theorems.hex_77.hex_de.Thm_Formalism_L2_SG_Pf_PCount_modKind_of
-- name    : Formalism.L2.SG.Pf.PCount.modKind_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:29:46.325905+00:00
-- url     : https://prove2.me/theorems/77de22a7-e7a1-5239-900b-b57b04526006
-- title:
--   PCount: mod Kind of
-- statement:
--   The PCount construction uses the mod Kind of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCountOfModUnits.lean#L93-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCountOfModUnits.lean#L93-L108

import Definitions.hex_ae.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadMAddCorner
import Definitions.hex_c7.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfModUnits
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
variable (Zd : LocDat D)

theorem Formalism.L2.SG.Pf.PCount.modKind_of (hU : ModUnits Zd) : ModKind Zd := by sorry
