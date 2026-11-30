-- Prove2me | Theorems.hex_93.hex_e0.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lift_col_mul
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.lift_col_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:04:48.362125+00:00
-- url     : https://prove2.me/theorems/93e0bd49-f439-5bc1-b8e8-538a893b5cd2
-- title:
--   Theta Mbe0 GWork: lift col mul
-- statement:
--   The Theta Mbe0 GWork construction uses the lift col mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/LiftMemHead.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/LiftMemHead.lean#L43-L45

import Definitions.hex_d0.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_GSteps
import Definitions.hex_da.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_LiftMemHead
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

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.lift_col_mul (A X : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (a : Fin (r + 1)) :
    (fun i => (A * X) i a) = A.mulVec fun i => X i a := by sorry
