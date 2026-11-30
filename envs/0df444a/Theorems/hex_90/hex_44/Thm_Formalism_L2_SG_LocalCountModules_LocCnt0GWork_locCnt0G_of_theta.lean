-- Prove2me | Theorems.hex_90.hex_44.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0GWork_locCnt0G_of_theta
-- name    : Formalism.L2.SG.LocalCountModules.LocCnt0GWork.locCnt0G_of_theta
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:32:18.892261+00:00
-- url     : https://prove2.me/theorems/90445839-7700-5216-94e6-7c4c08184fd9
-- title:
--   Loc Cnt0 GWork: loc Cnt0 G of theta
-- statement:
--   The Loc Cnt0 GWork construction uses the loc Cnt0 G of theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/ThetaLocalCount/LocCnt0GOfTheta.lean#L46-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/ThetaLocalCount/LocCnt0GOfTheta.lean#L46-L57

import Definitions.hex_b5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocCnt0G
import Definitions.hex_13.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_Common
import Definitions.hex_7b.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_ModularBoundZeroHolds
import Definitions.hex_fe.hex_80.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_ThetaLocalCount_LocCnt0GOfTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCnt0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem Formalism.L2.SG.LocalCountModules.LocCnt0GWork.locCnt0G_of_theta
    (h1 : Formalism.MainNotions.ThinScalesBound.AllLoc (fun M => ∀ r n, ThetaMbe0 M r n true)) :
    Formalism.L2.SG.LocalCountModules.LocCnt0G.LocCnt0G := by sorry
