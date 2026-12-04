-- Prove2me | Theorems.hex_9f.hex_78.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_SpanOmPf_om_X__c0772de09534
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_SpanOmPf_om_X__c0772de09534
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:54:09.236597+00:00
-- url     : https://prove2.me/theorems/9f78b7c0-5ece-5bfb-99dd-be90cb169816
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Span Om Pf om X  c0772de09534: P2 M Formalism L2 SG Pf Frame Global Patching FStar Span Om Pf om X  c0772de09534
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Span Om Pf om X  c0772de09534 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Span Om Pf om X  c0772de09534 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/OmegaHermitianZ.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/OmegaHermitianZ.lean#L22-L26

import Mathlib
import Definitions.hex_81.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsotropicSpanOrthogonalAnisotropicVector
import Definitions.hex_b8.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_OmegaHermitianZ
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.SpanOmPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T T' : D.host.E} (F : FlagG (VS D) D.R.rS T) (F' : FlagG (VS D) D.R.rS T')

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_SpanOmPf_om_X__c0772de09534 {y : (VS D).V} (hy : y ∈ F'.X) : (VS D).hT (Gom F.fvec F'.fvec) y = 0 := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«SpanOmPf».«om_X'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_SpanOmPf_om_X__c0772de09534
