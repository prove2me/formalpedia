-- Prove2me | Theorems.hex_51.hex_05.Thm_PI_LocCntLat_GC_dual_mem_sharp
-- name    : PI.LocCntLat.GC.dual_mem_sharp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:23:14.620047+00:00
-- url     : https://prove2.me/theorems/5105d356-39ba-5003-b0ad-46b53bd87407
-- title:
--   GC: dual mem sharp
-- statement:
--   The GC construction uses the dual mem sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueConvA.lean#L75-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueConvA.lean#L75-L89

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

theorem PI.LocCntLat.GC.dual_mem_sharp (H : HermSp M V) {r : ℕ} (t : Term V M r) {u : V}
    (hu : u ∈ Submodule.span E (Set.range (H.MMfam t))) (j : Fin (r + 1) ⊕ Fin (r + 1))
    (hu' : ∀ i, H.h u (H.MMfam t i) = if i = j then 1 else 0) : u ∈ MMsharp H t := by sorry
