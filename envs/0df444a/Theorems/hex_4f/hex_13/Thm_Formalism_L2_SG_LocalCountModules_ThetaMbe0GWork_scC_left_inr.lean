-- Prove2me | Theorems.hex_4f.hex_13.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_scC_left_inr
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.scC_left_inr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:13:19.366043+00:00
-- url     : https://prove2.me/theorems/4f13d979-04b0-59d7-8264-b751ae60b9f7
-- title:
--   Theta Mbe0 GWork: sc C left inr
-- statement:
--   The Theta Mbe0 GWork construction uses the sc C left inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/ScCApplyInlInl.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/ScCApplyInlInl.lean#L33-L41

import Definitions.hex_99.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScaleB
import Definitions.hex_8d.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_ThetaGC
import Definitions.hex_a5.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScCApplyInlInl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {E : Type} [CommRing E] (cj : E →+* E) (qi : E) {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.scC_left_inr (α β : E) (G : Matrix (Ix r) (Ix r) E) (a : Fin (r + 1)) (j : Ix r) :
    ((scC r α β).transpose * G) (Sum.inr a) j =
      (if a = Fin.last r then α else 1) * G (Sum.inr a) j +
        (if a = Fin.last r then β * G (Sum.inl (Fin.last r)) j else 0) := by sorry
