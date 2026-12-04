-- Prove2me | Theorems.hex_ce.hex_04.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_locF__eq_e3f835c0bb49
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_locF__eq_e3f835c0bb49
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:06:00.336041+00:00
-- url     : https://prove2.me/theorems/ce04d18a-b91e-53b9-ae64-2ce02f6dca26
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Beta I loc F  eq e3f835c0bb49: P2 M Formalism L2 SG Pf Frame Global Patching FStar Beta I loc F  eq e3f835c0bb49
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Beta I loc F  eq e3f835c0bb49 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Beta I loc F  eq e3f835c0bb49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIA.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIA.lean#L23-L23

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

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_locF__eq_e3f835c0bb49 (b : Fin (D.R.rS + 1)) : locF' Zd p G b = sF' Zd p b • baseChange₂ D p (frame G b) := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«BetaI».«locF'_eq» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_locF__eq_e3f835c0bb49
