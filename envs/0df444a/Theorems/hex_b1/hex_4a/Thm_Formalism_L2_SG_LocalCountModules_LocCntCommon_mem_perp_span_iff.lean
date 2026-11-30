-- Prove2me | Theorems.hex_b1.hex_4a.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_mem_perp_span_iff
-- name    : Formalism.L2.SG.LocalCountModules.LocCntCommon.mem_perp_span_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:10:03.251995+00:00
-- url     : https://prove2.me/theorems/b14a41a5-5f9b-5e44-af64-0f03472fd687
-- title:
--   Loc Cnt Common: mem perp span iff
-- statement:
--   The Loc Cnt Common construction uses the mem perp span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/MemPerpSpanIff.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/MemPerpSpanIff.lean#L13-L23

import Definitions.hex_a8.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_HSumRight
import Definitions.hex_6c.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_MemPerpSpanIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)

theorem Formalism.L2.SG.LocalCountModules.LocCntCommon.mem_perp_span_iff {ι : Type} (s : ι → V) (v : V) :
    v ∈ H.perp (Submodule.span E (Set.range s)) ↔ ∀ i, H.h v (s i) = 0 := by sorry
