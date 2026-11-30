-- Prove2me | Theorems.hex_6c.hex_08.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_head_dlast
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.head_dlast
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:11:28.930497+00:00
-- url     : https://prove2.me/theorems/6c087d7d-df49-5312-83fa-7f21928928a8
-- title:
--   Theta Mbe0 GWork: head dlast
-- statement:
--   The Theta Mbe0 GWork construction uses the head dlast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/ScaleFinal.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/ScaleFinal.lean#L40-L43

import Definitions.hex_9e.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_CardThetaGCScale
import Definitions.hex_eb.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_SecondProjConjAlgebra
import Definitions.hex_69.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScaleFinal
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
variable {E : Type} [CommRing E] {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.head_dlast (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (α : E) :
    (Zh * dlast r α).submatrix Fin.castSucc Fin.castSucc = Zh.submatrix Fin.castSucc Fin.castSucc := by sorry
