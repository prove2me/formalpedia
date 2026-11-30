-- Prove2me | Theorems.hex_a1.hex_3e.Thm_P2M_PI_LocCntLat_GC_h_smul_right__061044b9c53c
-- name    : P2M_PI_LocCntLat_GC_h_smul_right__061044b9c53c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:39:56.598343+00:00
-- url     : https://prove2.me/theorems/a13ea1b6-f64a-561c-84d4-3daf1868911c
-- title:
--   P2 M PI Loc Cnt Lat GC h smul right  061044b9c53c: P2 M PI Loc Cnt Lat GC h smul right  061044b9c53c
-- statement:
--   The P2 M PI Loc Cnt Lat GC h smul right  061044b9c53c construction uses the P2 M PI Loc Cnt Lat GC h smul right  061044b9c53c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueConvA.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueConvA.lean#L20-L21

import Definitions.hex_88.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueEtaPf
import Definitions.hex_52.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueConvA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Matrix
open PI PI.LocCntLat PI.LocCntLat.GC
open PI.LocCntLat.GE
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]

theorem P2M_PI_LocCntLat_GC_h_smul_right__061044b9c53c (H : HermSp M V) (a : E) (x y : V) : H.h x (a • y) = M.L.cj a * H.h x y := by sorry

alias «PI».«LocCntLat».«GC».«h_smul_right'» := P2M_PI_LocCntLat_GC_h_smul_right__061044b9c53c
