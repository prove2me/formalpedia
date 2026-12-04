-- Prove2me | Theorems.hex_a8.hex_eb.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_bcP_X__ac14712aa5e9
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_bcP_X__ac14712aa5e9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:05:45.4559+00:00
-- url     : https://prove2.me/theorems/a8eb30ba-173e-559d-9d21-9f3bc9d3eaef
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Beta I bc P X  ac14712aa5e9: P2 M Formalism L2 SG Pf Frame Global Patching FStar Beta I bc P X  ac14712aa5e9
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Beta I bc P X  ac14712aa5e9 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Beta I bc P X  ac14712aa5e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIA.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIA.lean#L46-L55

import Mathlib
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
import Definitions.hex_a9.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdN
import Definitions.hex_f7.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIA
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
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open BwdNP
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D)
variable (p : PlF D) {T' : D.host.E} (G : LFlag (VS D) D.R.rS T')

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_bcP_X__ac14712aa5e9 {x : (VS D).V} (hx : x ∈ Xsp G) : baseChange₂ D p x ∈ (locH Zd p).X (locF' Zd p G) := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«BetaI».«bcP_X'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_bcP_X__ac14712aa5e9
