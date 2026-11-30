-- Prove2me | Theorems.hex_5b.hex_92.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_om_f__69f846cdc73b
-- name    : P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_om_f__69f846cdc73b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:56:42.353131+00:00
-- url     : https://prove2.me/theorems/5b922579-30b8-5535-b84c-d7a507c11861
-- title:
--   P2 M Formalism L2 SG Local Count Modules Loc Cnt Common h om f  69f846cdc73b: P2 M Formalism L2 SG Local Count Modules Loc Cnt Common h om f  69f846cdc73b
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Loc Cnt Common h om f  69f846cdc73b construction uses the P2 M Formalism L2 SG Local Count Modules Loc Cnt Common h om f  69f846cdc73b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/MemPerpSpanIff.lean#L41-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/MemPerpSpanIff.lean#L41-L53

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
variable {r : ℕ}

theorem P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_om_f__69f846cdc73b (f f' : Fin (r + 1) → V) (b : Fin (r + 1)) :
    H.h (H.om f f') (f' b) = if b = Fin.last r then M.L.cj (H.Zhat f f').det else 0 := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«LocCntCommon».«h_om_f'» := P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_om_f__69f846cdc73b
