-- Prove2me | Theorems.hex_70.hex_2f.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lstar_add
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.lstar_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:45:05.86576+00:00
-- url     : https://prove2.me/theorems/702f6cc5-357e-549b-a5fa-e7fa2dfc836a
-- title:
--   Theta Mbe0 GWork: lstar add
-- statement:
--   The Theta Mbe0 GWork construction uses the lstar add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/LiftMemHead.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/LiftMemHead.lean#L26-L28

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

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.lstar_add (σ : R →+* R) (X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    lstar σ (X + Y) = lstar σ X + lstar σ Y := by sorry
