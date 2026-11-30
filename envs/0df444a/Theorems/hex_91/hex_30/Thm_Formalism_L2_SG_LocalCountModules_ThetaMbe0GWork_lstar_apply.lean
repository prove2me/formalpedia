-- Prove2me | Theorems.hex_91.hex_30.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lstar_apply
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.lstar_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:44:08.807875+00:00
-- url     : https://prove2.me/theorems/91300b3e-b01a-5fc8-9ebe-eb01c03771e5
-- title:
--   Theta Mbe0 GWork: lstar apply
-- statement:
--   The Theta Mbe0 GWork construction uses the lstar apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/LiftMemHead.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/LiftMemHead.lean#L19-L20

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

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.lstar_apply (σ : R →+* R) (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (i j : Fin (r + 1)) :
    lstar σ X i j = σ (X j i) := by sorry
