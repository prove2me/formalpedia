-- Prove2me | Theorems.hex_aa.hex_91.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lift_QE
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.lift_QE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:44:59.934937+00:00
-- url     : https://prove2.me/theorems/aa919bc7-40d5-5500-8036-8b2d5bbfbfcd
-- title:
--   Theta Mbe0 GWork: lift QE
-- statement:
--   The Theta Mbe0 GWork construction uses the lift QE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/LiftMemHead.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/LiftMemHead.lean#L47-L54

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

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.lift_QE (σ : R →+* R) (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hQ : ∀ j, Q (Fin.last r) j = if j = Fin.last r then 1 else 0) : lstar σ Q * liftE r = liftE r := by sorry
