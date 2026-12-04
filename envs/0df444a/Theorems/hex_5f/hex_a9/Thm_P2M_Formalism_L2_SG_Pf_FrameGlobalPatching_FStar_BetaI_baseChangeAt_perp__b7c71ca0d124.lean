-- Prove2me | Theorems.hex_5f.hex_a9.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_baseChangeAt_perp__b7c71ca0d124
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_baseChangeAt_perp__b7c71ca0d124
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:05:44.701474+00:00
-- url     : https://prove2.me/theorems/5fa9c27d-c084-50f4-9875-6eef338a1806
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Beta I base Change At perp  b7c71ca0d124: P2 M Formalism L2 SG Pf Frame Global Patching FStar Beta I base Change At perp  b7c71ca0d124
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Beta I base Change At perp  b7c71ca0d124 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Beta I base Change At perp  b7c71ca0d124 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIA.lean#L57-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIA.lean#L57-L70

import Mathlib
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
import Definitions.hex_a9.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdN
import Definitions.hex_f7.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIA
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_77.hex_ca.Thm_PI_TCS_TrE_perp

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

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_baseChangeAt_perp__b7c71ca0d124 {m : (VS D).V} (hm : m ∈ orth (VS D) (Xsp G)) :
    baseChange₂ D p m ∈ (locH Zd p).perp ((locH Zd p).X (locF' Zd p G)) := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«BetaI».«baseChangeAt_perp'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_baseChangeAt_perp__b7c71ca0d124
