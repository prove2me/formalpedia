-- Prove2me | Theorems.hex_c8.hex_70.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lift_EK
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.lift_EK
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:59:29.577801+00:00
-- url     : https://prove2.me/theorems/c870dd7c-e5e5-5b3f-9d38-0ff70b8408cd
-- title:
--   Theta Mbe0 GWork: lift EK
-- statement:
--   The Theta Mbe0 GWork construction uses the lift EK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/LiftMemHead.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/LiftMemHead.lean#L65-L71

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

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.lift_EK (σ : R →+* R) (K : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hK : ∀ i, K i (Fin.last r) = 0) : liftE r * lstar σ K = 0 := by sorry
