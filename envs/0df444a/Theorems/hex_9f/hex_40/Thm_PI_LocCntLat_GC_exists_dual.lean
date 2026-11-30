-- Prove2me | Theorems.hex_9f.hex_40.Thm_PI_LocCntLat_GC_exists_dual
-- name    : PI.LocCntLat.GC.exists_dual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:23:13.441338+00:00
-- url     : https://prove2.me/theorems/9f40f7dc-eca2-5773-a9ed-352906e7028b
-- title:
--   GC: exists dual
-- statement:
--   The GC construction uses the exists dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueConvA.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueConvA.lean#L43-L47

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
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem PI.LocCntLat.GC.exists_dual (H : HermSp M V) (g : ι → V) (hG : IsUnit (H.gram g).det) (j : ι) :
    ∃ u ∈ Submodule.span E (Set.range g), ∀ i, H.h u (g i) = if i = j then 1 else 0 := by sorry
