-- Prove2me | Theorems.hex_62.hex_60.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_mbEqv_mk
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.mbEqv_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:17:34.562596+00:00
-- url     : https://prove2.me/theorems/6260bb90-82f5-4fc0-8dd8-f45153fe976c
-- title:
--   Theta Mbe0 GWork: mb Eqv mk
-- statement:
--   The Theta Mbe0 GWork construction uses the mb Eqv mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/ScaleB.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/ScaleB.lean#L70-L71

import Definitions.hex_da.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_LiftMemHead
import Definitions.hex_99.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScaleB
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
variable {R : Type} [CommRing R] {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.mbEqv_mk (Z Z' : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (h) (v : Fin (r + 1) → R) :
    mbEqv Z Z' h (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := by sorry
