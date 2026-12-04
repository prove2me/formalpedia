-- Prove2me | Theorems.hex_70.hex_fa.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_SpanOmPf_hsw__ca23fb76ea83
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_SpanOmPf_hsw__ca23fb76ea83
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:41:16.369769+00:00
-- url     : https://prove2.me/theorems/70fa2dd6-8937-5545-ac22-ab7dabec845b
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Span Om Pf hsw  ca23fb76ea83: P2 M Formalism L2 SG Pf Frame Global Patching FStar Span Om Pf hsw  ca23fb76ea83
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Span Om Pf hsw  ca23fb76ea83 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Span Om Pf hsw  ca23fb76ea83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsotropicSpanOrthogonalAnisotropicVector.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsotropicSpanOrthogonalAnisotropicVector.lean#L17-L17

import Mathlib
import Definitions.hex_4e.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaID
import Definitions.hex_ee.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfK
import Definitions.hex_f1.hex_4d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdNA
import Definitions.hex_81.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsotropicSpanOrthogonalAnisotropicVector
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
variable {D : Formalism.BasicNotions.D7}

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_SpanOmPf_hsw__ca23fb76ea83 (x y : (VS D).V) : (VS D).hT y x = star ((VS D).hT x y) := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«SpanOmPf».«hsw'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_SpanOmPf_hsw__ca23fb76ea83
