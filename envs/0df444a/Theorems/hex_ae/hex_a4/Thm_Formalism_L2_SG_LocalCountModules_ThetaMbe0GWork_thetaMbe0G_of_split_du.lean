-- Prove2me | Theorems.hex_ae.hex_a4.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_thetaMbe0G_of_split_du
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.thetaMbe0G_of_split_du
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:59:54.710771+00:00
-- url     : https://prove2.me/theorems/aea4df2f-f9c7-5504-90c5-734495b4218e
-- title:
--   Theta Mbe0 GWork: theta Mbe0 G of split du
-- statement:
--   The Theta Mbe0 GWork construction uses the theta Mbe0 G of split du property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/ThetaMbe0GOfSplitDu.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/ThetaMbe0GOfSplitDu.lean#L13-L17

import Definitions.hex_3a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_ThetaMbe0GOf
import Definitions.hex_6c.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_SelfDualLatticesOneOrbit
import Definitions.hex_3e.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_CoordGHolds
import Definitions.hex_d3.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_DetAddCor
import Definitions.hex_e4.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_SecondProjConjApply
import Definitions.hex_09.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_ThetaMbe0GOfSplitDu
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.thetaMbe0G_of_split_du (hS : StepSplit) (hD : StepDu) {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Model F E) (r n : ℕ) : ThetaMbe0 M r n true := by sorry
