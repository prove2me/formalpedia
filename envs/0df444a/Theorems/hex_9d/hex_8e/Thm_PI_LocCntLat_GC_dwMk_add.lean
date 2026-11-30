-- Prove2me | Theorems.hex_9d.hex_8e.Thm_PI_LocCntLat_GC_dwMk_add
-- name    : PI.LocCntLat.GC.dwMk_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:43:13.12045+00:00
-- url     : https://prove2.me/theorems/9d8eb5f3-3a38-5982-ab0b-b80930fc08da
-- title:
--   GC: dw Mk add
-- statement:
--   The GC construction uses the dw Mk add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueConvPf.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueConvPf.lean#L22-L23

import Definitions.hex_52.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueConvA
import Definitions.hex_58.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueConvPf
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

theorem PI.LocCntLat.GC.dwMk_add (H : HermSp M V) {r : ℕ} (t : Term V M r) (N : Submodule M.L.O V) (a b : ↥(ThSharp H t N)) :
    dwMk H t N (a + b) = dwMk H t N a + dwMk H t N b := by sorry
