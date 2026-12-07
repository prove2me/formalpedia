-- Prove2me | Theorems.hex_d3.hex_21.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_IotaBP_mem_O_M
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP.mem_O_M
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:20:01.704483+00:00
-- url     : https://prove2.me/theorems/d32138de-b47d-5832-b663-e87438a39b85
-- title:
--   Iota BP: mem O M
-- statement:
--   The Iota BP construction uses the mem O M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIIotaA.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIIotaA.lean#L37-L38

import Mathlib
import Definitions.hex_e8.hex_30.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIC
import Definitions.hex_9f.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AdmissibleLocalPartner
import Definitions.hex_9d.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfQ
import Definitions.hex_44.hex_d6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIIotaA
import Theorems.hex_3c.hex_20.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_mem_O_M

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP.mem_O_M {a : (D.s.atP p).Ep} (ha : a ∈ (D.s.atP p).O) : a ∈ (Zd.M p).L.O := by sorry
