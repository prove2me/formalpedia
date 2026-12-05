-- Prove2me | Theorems.hex_81.hex_fb.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_locF__eq_b16dfa8f538c
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_locF__eq_b16dfa8f538c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:22:11.267991+00:00
-- url     : https://prove2.me/theorems/81fb1e86-f3d4-5ba7-b04d-0e674219277d
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar loc F  eq b16dfa8f538c: P2 M Formalism L2 SG Pf Frame Global Patching FStar loc F  eq b16dfa8f538c
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar loc F  eq b16dfa8f538c construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar loc F  eq b16dfa8f538c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LastCoordMem.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LastCoordMem.lean#L27-L28

import Mathlib
import Definitions.hex_c6.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemOfBcPMem
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_43.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IotaFIntMem
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_72.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocEqOfLocFEq
import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_ae.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentCoprimeSplit
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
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
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdCut
open Formalism.L2.SG.Pf.AtPt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_locF__eq_b16dfa8f538c {T' : D.host.E} (F' : LFlag (VS D) D.R.rS T') (b : Fin (D.R.rS + 1)) :
    locF' Zd p F' b = uF Zd p b • baseChange₂ D p (frame F' b) := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«locF'_eq» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_locF__eq_b16dfa8f538c
